/-
Copyright (c) 2026 Microsoft Corporation. All rights reserved.

The key table: literal keys of graph nodes, hash-consed, each with the id of its complement;
and the structural checks on keys: implication of a clause by a formula, and tautology of a
clause. Mirrors `lean/checker/refcheck.py`.
-/
import Std.Data.HashMap
import Std.Data.HashSet
import Z3Checker.Basic

namespace Z3Checker

/-- `t ≤ 0`, as a constant when `t` has no variable. An integer-valued `t` is divided by the gcd
of its coefficients, its constant rounded up (`Lin.tighten`), so that an atom and the one Z3
divides it into have one key. -/
def normLe (t : Lin) : KNode :=
  if t.coefs.isEmpty then .const (decide (t.const ≤ 0)) else .le t.tighten.reduce

/-- `t < 0`, as a constant when `t` has no variable, tightened to `t + 1 ≤ 0` (and divided as
in `normLe`) when `t` is integer-valued. -/
def normLt (t : Lin) : KNode :=
  if t.coefs.isEmpty then .const (decide (t.const < 0))
  else if t.isInt then .le (t.addConst 1).tighten.reduce
  else .lt t.reduce

/-- `t = 0` (or `t ≠ 0`), the first coefficient made positive; a constant when `t` has no
variable, or is integer-valued and the gcd of its coefficients does not divide its constant. -/
def normEq (t : Lin) (pos : Bool) : KNode :=
  match t.coefs with
  | [] => .const (decide (t.const = 0) == pos)
  | (_, c) :: _ =>
    if t.noIntRoot then .const (!pos)
    else if c < 0 then .eq t.neg.reduce pos else .eq t.reduce pos

/-- The key table. `nodes[i]` is key `i`, `neg[i]` the id of its complement, and `idx` finds
the id of a key; `idx` is only a cache: every answer is checked against `nodes`. -/
structure Tab where
  nodes : Array KNode := #[]
  neg : Array Nat := #[]
  idx : Std.HashMap KNode Nat := {}
  deriving Inhabited

namespace Tab

/-- The id of the complement of key `i`. -/
def negOf (tab : Tab) (i : Nat) : Nat := tab.neg.getD i i

/-- The complement of a key whose members are in the table. -/
def negNode (tab : Tab) : KNode → KNode
  | .le t => normLt t.neg
  | .lt t => normLe t.neg
  | .eq t p => .eq t (!p)
  | .b v p => .b v (!p)
  | .atom n p => .atom n (!p)
  | .const v => .const (!v)
  | .and ks => .or (ks.map tab.negOf)
  | .or ks => .and (ks.map tab.negOf)

def find? (tab : Tab) (k : KNode) : Option Nat :=
  match tab.idx[k]? with
  | some i => if tab.nodes[i]? == some k then some i else none
  | none => none

/-- The id of key `k`, added with its complement when new. -/
def intern (tab : Tab) (k : KNode) : Nat × Tab :=
  match tab.find? k with
  | some i => (i, tab)
  | none =>
    let i := tab.nodes.size
    let nk := tab.negNode k
    match tab.find? nk with
    | some j => (i, { nodes := tab.nodes.push k, neg := tab.neg.push j, idx := tab.idx.insert k i })
    | none => (i, { nodes := (tab.nodes.push k).push nk, neg := (tab.neg.push (i + 1)).push i,
                    idx := (tab.idx.insert k i).insert nk (i + 1) })

end Tab

/-- The table holding the constants: `false` is key 0, `true` key 1. -/
def Tab.init : Tab :=
  { nodes := #[.const false, .const true], neg := #[1, 0],
    idx := (({} : Std.HashMap KNode Nat).insert (.const false) 0).insert (.const true) 1 }

/-- Nested conjunctions (disjunctions) with at most this many members are spliced into their
parent; wider ones stay one member, so that chains of binary connectives do not build keys of
every length. -/
def spliceMax : Nat := 256

/-- One member of a conjunction (`isAnd`) or disjunction: small members of the same kind spliced in,
neutral constants dropped, an absorbing constant absorbs (`none`). -/
def flattenStep (tab : Tab) (isAnd : Bool) : Option (Array Nat) → Nat → Option (Array Nat)
  | none, _ => none
  | some out, i =>
    match tab.nodes[i]? with
    | some (.const v) => if v == isAnd then some out else none
    | some (.and ms) => if isAnd && ms.size ≤ spliceMax then some (out ++ ms) else some (out.push i)
    | some (.or ms) => if !isAnd && ms.size ≤ spliceMax then some (out ++ ms) else some (out.push i)
    | _ => some (out.push i)

/-- The conjunction (`isAnd`) or disjunction of keys. -/
def flatten (tab : Tab) (isAnd : Bool) (ids : List Nat) : Nat × Tab :=
  match ids.foldl (flattenStep tab isAnd) (some #[]) with
  | none => tab.intern (.const !isAnd)
  | some out =>
    if h : out.size = 1 then (out[0], tab)
    else if out.size = 0 then tab.intern (.const isAnd)
    else tab.intern (if isAnd then .and out else .or out)

/-- `(x1 ∨ y1) ∧ (x2 ∨ y2)`. -/
def andOfOrs (tab : Tab) (x1 y1 x2 y2 : Nat) : Nat × Tab :=
  let r1 := flatten tab false [x1, y1]
  let r2 := flatten r1.2 false [x2, y2]
  flatten r2.2 true [r1.1, r2.1]

/-- The ids of keys, interned in order. -/
def internAll (tab : Tab) : List KNode → List Nat × Tab
  | [] => ([], tab)
  | k :: ks =>
    let r1 := tab.intern k
    let r2 := internAll r1.2 ks
    (r1.1 :: r2.1, r2.2)

/-- What the forward pass stores per node: its linear form (arithmetic nodes that are linear),
the key id of the node as a positive literal, and the key id of its definition (true but for an
arithmetic `ite`, which is a variable of its own: its definition says which branch it equals;
and for an integer quotient, defined by the two bounds of Euclidean division). -/
structure Info where
  lin : Option Frac
  key : Nat
  defn : Nat := 1
  deriving Inhabited

/-- The variable of term node `n`: even when integer-valued. -/
def termVar (n : Nat) (isInt : Bool) : Frac := Frac.var (2 * n + if isInt then 0 else 1)

/-- The info of an arithmetic `ite` node `n` (condition key `kc`, its complement `nc`, branch
keys `ka`, `kb`, branch forms `la`, `lb`): a variable of its own, defined by
`(c → n = a) ∧ (¬c → n = b)`. -/
def iteInfo (tab : Tab) (n nc kc ka kb : Nat) (la lb : Frac) : Info × Tab :=
  let r := andOfOrs tab nc ka kc kb
  let v := termVar n (la.isInt && lb.isInt)
  let ea := r.2.intern (normEq (v.diff la) true)
  let eb := ea.2.intern (normEq (v.diff lb) true)
  let d := andOfOrs eb.2 nc ea.1 kc eb.1
  ({ lin := some v, key := r.1, defn := d.1 }, d.2)

/-- The info of the quotient node `n` of a term with the integer-valued form `la` by `k ≠ 0`: an
integer variable `q` of its own, defined by `k * q ≤ a ∧ a ≤ k * q + (|k| - 1)`, which is what
Euclidean division means. Z3's lemmas about the quotient and the remainder are checked against
this definition (`Step.defn`). -/
def divInfo (tab : Tab) (n : Nat) (k : Int) (la : Frac) : Info × Tab :=
  let kq := (termVar n true).smul k
  let r := tab.intern (.atom n true)
  let lo := r.2.intern (normLe (kq.diff la))
  let hi := lo.2.intern (normLe (la.diff (kq.add (Frac.num (((k.natAbs : Int) - 1 : Int) : Rat)))))
  let d := flatten hi.2 true [lo.1, hi.1]
  ({ lin := some (termVar n true), key := r.1, defn := d.1 }, d.2)

/-- The linear form of the remainder node `n` of node `a` (form `la`) by `k`: `a - k * q` when
`k ≠ 0`, `la` is integer-valued and `d` is the node of the quotient `q` of `a` by `k`, below `n`
and above `a`. Then the remainder needs no definition: its bounds are the quotient's. Otherwise
an integer variable of its own, about which nothing is known. -/
def modLin (g : Array Node) (n a : Nat) (k : Int) (d : Nat) (la : Option Frac) : Frac :=
  match la, g[d]? with
  | some la, some (.idiv a' k') =>
    if k != 0 && la.isInt && a' == a && k' == k && decide (a < d) && decide (d < n)
    then la.sub ((termVar d true).smul k) else termVar n true
  | _, _ => termVar n true

/-- The info of node `n` of the graph `g`, given that of the nodes before it. A child not below
`n` reads as `(0, false)`, as in `value`. -/
def nodeInfo (g : Array Node) (infos : Array Info) (n : Nat) (node : Node) (tab : Tab) : Info × Tab :=
  let lin := fun (a : Nat) => if a < n then (infos[a]?.bind (·.lin)) else some (Frac.num 0)
  let key := fun (a : Nat) => if a < n then (infos[a]?.map (·.key)).getD 0 else 0
  let neg := fun (a : Nat) => tab.negOf (key a)
  let lins := fun (xs : Array Nat) => xs.toList.mapM lin
  let rel := fun (a b : Nat) (f : Lin → KNode) =>
    match lin a, lin b with
    | some la, some lb => tab.intern (f (la.diff lb))
    | _, _ => tab.intern (.atom n true)
  let arith := fun (l : Option Frac) =>
    let r := tab.intern (.atom n true)
    (({ lin := l, key := r.1 } : Info), r.2)
  let formula := fun (r : Nat × Tab) => (({ lin := none, key := r.1 } : Info), r.2)
  match node with
  | .iv => arith (some (termVar n true))
  | .rv => arith (some (termVar n false))
  -- an application is a variable of its own: nothing here relates it to its arguments
  | .app _ isInt _ => arith (some (termVar n isInt))
  | .idiv a k =>
    match lin a with
    | some la => if k != 0 && la.isInt then divInfo tab n k la else arith (some (termVar n true))
    | none => arith (some (termVar n true))
  | .imod a k d => arith (some (modLin g n a k d (lin a)))
  | .num k => arith (some (Frac.num k))
  | .add xs => arith ((lins xs).map (·.foldl Frac.add (Frac.num 0)))
  | .sub xs => arith ((lins xs).bind fun ls => match ls with
      | [] => none
      | l :: rest => some (rest.foldl Frac.sub l))
  | .neg a => arith ((lin a).map Frac.neg)
  | .mul k a => arith ((lin a).map (Frac.smul k))
  -- a product is a variable of its own: nothing here relates it to its factors. It is an
  -- integer when every factor is integer-valued, and has no linear form otherwise (`check`
  -- accepts no certificate with such a product)
  | .prod xs => arith (if xs.toList.all (fun a => match lin a with
      | some l => l.isInt
      | none => false) then some (termVar n true) else none)
  | .bv => formula (tab.intern (.b n true))
  -- a formula about the function symbols: an atom of its own, used only by the step that names it
  | .pred .. | .arr .. => formula (tab.intern (.atom n true))
  | .tt => formula (1, tab)
  | .ff => formula (0, tab)
  | .not a => formula (neg a, tab)
  | .and xs => formula (flatten tab true (xs.toList.map key))
  | .or xs => formula (flatten tab false (xs.toList.map key))
  | .imp a b => formula (flatten tab false [neg a, key b])
  | .iff a b => formula (andOfOrs tab (neg a) (key b) (key a) (neg b))
  | .xor a b => formula (andOfOrs tab (key a) (key b) (neg a) (neg b))
  | .ite c a b =>
    match lin a, lin b with
    | some la, some lb => iteInfo tab n (neg c) (key c) (key a) (key b) la lb
    | _, _ => formula (andOfOrs tab (neg c) (key a) (key c) (key b))
  | .le a b => formula (rel a b normLe)
  | .lt a b => formula (rel a b normLt)
  | .ge a b => formula (rel a b fun d => normLe d.neg)
  | .gt a b => formula (rel a b fun d => normLt d.neg)
  | .eq a b => formula (rel a b fun d => normEq d true)
  | .distinct xs =>
    match xs.toList with
    | [a, b] => formula (rel a b fun d => normEq d false)
    | ys =>
      match ys.mapM lin with
      | none => formula (tab.intern (.atom n true))
      | some ls =>
        let pairs := ls.zipIdx.flatMap fun (x, i) => (ls.drop (i + 1)).map fun y => normEq (x.diff y) false
        let r := internAll tab pairs
        formula (flatten r.2 true r.1)

/-- The infos of all nodes, in order, and the key table. -/
def infos (g : Array Node) : Array Info × Tab :=
  g.foldl (fun (acc : Array Info × Tab) node =>
    let r := nodeInfo g acc.1 acc.1.size node acc.2
    (acc.1.push r.1, r.2)) (#[], Tab.init)

/-- The key id of a signed literal (node `|l| - 1`); none for a node out of range. -/
def litKey (inf : Array Info) (tab : Tab) (l : Int) : Option Nat :=
  inf[l.natAbs - 1]?.map fun i => if l > 0 then i.key else tab.negOf i.key

/-! ## Structural checks -/

mutual
/-- Whether key `k` implies the disjunction of the keys `target`: `k` is one of them, false, a
conjunction with a member that does, or a disjunction whose members all do. Memoized per key,
since keys share members. -/
def impliesGo (tab : Tab) (target : List Nat) (k : Nat) : StateM (Std.HashMap Nat Bool) Bool := do
  match (← get)[k]? with
  | some r => return r
  | none =>
    let r ← match tab.nodes[k]? with
      | some (.and ms) => do
        let any ← impliesList tab target k true ms.toList
        pure (any || target.contains k)
      | some (.or ms) => do
        let all ← impliesList tab target k false ms.toList
        pure (all || target.contains k)
      | some (.const false) => pure true
      | _ => pure (target.contains k)
    modify (·.insert k r)
    return r
  termination_by (k + 1, 0)
  decreasing_by all_goals (simp_wf; simp only [Prod.lex_def]; omega)

/-- Whether some (`isAny`) or every member of `ms` below `bound` implies `target`; a member
not below `bound` counts as not implying it. -/
def impliesList (tab : Tab) (target : List Nat) (bound : Nat) (isAny : Bool) :
    List Nat → StateM (Std.HashMap Nat Bool) Bool
  | [] => pure (!isAny)
  | m :: ms => do
    let r ← if _h : m < bound then impliesGo tab target m else pure false
    if r == isAny then pure isAny else impliesList tab target bound isAny ms
  termination_by ms => (bound, ms.length + 1)
  decreasing_by all_goals (simp_wf; simp only [Prod.lex_def, true_and]; omega)
end

def implies (tab : Tab) (target : List Nat) (k : Nat) : Bool :=
  (impliesGo tab target k).run' {}

/-- The conjunction with the fewest members, first in order among equals. -/
def smallestAnd (tab : Tab) (flat : List Nat) : Option (Nat × Array Nat) :=
  flat.foldl (fun best k =>
    match (tab.nodes[k]? : Option KNode) with
    | some (.and ms) =>
      match best with
      | some (_, bs) => if ms.size < bs.size then some (k, ms) else best
      | none => some (k, ms)
    | _ => best) none

/-- Whether the disjunction of the keys `ks` is a tautology: after splicing disjunctions, a true
constant or a member whose complement is present (for a conjunction: all members of its
complement); otherwise split the smallest conjunction, each member a branch, at most `fuel`
levels deep. -/
def valid (tab : Tab) : Nat → List Nat → Bool
  | 0, _ => false
  | fuel + 1, ks =>
    let flat := ks.flatMap fun k => match (tab.nodes[k]? : Option KNode) with
      | some (.or ms) => ms.toList
      | _ => [k]
    let inFlat := Std.HashSet.ofList flat
    let complemented := fun k =>
      let n := tab.negOf k
      match (tab.nodes[n]? : Option KNode) with
      | some (.or ms) => ms.all inFlat.contains
      | _ => inFlat.contains n
    if flat.any (fun k => tab.nodes[k]? == some (.const true)) || flat.any complemented then true
    else match smallestAnd tab flat with
      | none => false
      | some (best, ms) => ms.toList.all fun m => valid tab fuel (m :: flat.erase best)

/-- Depth of the tautology search. -/
def validFuel : Nat := 4

end Z3Checker
