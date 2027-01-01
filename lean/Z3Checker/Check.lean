/-
Copyright (c) 2026 Microsoft Corporation. All rights reserved.

The certificate, its steps, and the checker. Mirrors `lean/checker/refcheck.py`.
-/
import Std.Data.HashMap
import Z3Checker.Keys

namespace Z3Checker

/-- A step; `id` is its clause id, the number of steps before it. -/
inductive Step where
  | assume (id assertion : Nat) (lits : Array Int)
  | defn (id node : Nat) (lits : Array Int)
  | taut (id : Nat) (lits : Array Int)
  | farkas (id : Nat) (lits : Array Int) (coeffs : Array Int)
  | split (id : Nat) (lits : Array Int) (below above : Array Int)
  | rup (id : Nat) (lits : Array Int) (hints : Array Nat)
  | congr (id : Nat) (lits : Array Int)
  | chain (id : Nat) (lits : Array Int)
  | store (id assertion : Nat) (lits : Array Int)
  | prod (id : Nat) (lits : Array Int) (term : Nat) (prods : Array Nat)
  | obligation (id : Nat) (lits : Array Int)
  | unjustified (id : Nat) (lits : Array Int)
  deriving Repr, Inhabited

def Step.lits : Step → Array Int
  | .assume _ _ l | .defn _ _ l | .taut _ l | .farkas _ l _ | .split _ l _ _ | .rup _ l _ | .congr _ l
  | .chain _ l | .store _ _ l | .prod _ l _ _
  | .obligation _ l | .unjustified _ l => l

def Step.id : Step → Nat
  | .assume i _ _ | .defn i _ _ | .taut i _ | .farkas i _ _ | .split i _ _ _ | .rup i _ _ | .congr i _
  | .chain i _ | .store i _ _ | .prod i _ _ _
  | .obligation i _ | .unjustified i _ => i

structure Cert where
  nodes : Array Node
  names : Array (Nat × String)
  assertions : Array Nat
  steps : Array Step
  deriving Inhabited

/-- Do the coefficients sum the premises (`le t`: `t ≤ 0`, `lt t`: `t < 0`, `eq t true`:
`t = 0`) to a contradiction: no variable left and a positive constant, or a zero constant with a
strict premise of positive coefficient (`strict`)? A false constant premise with a nonzero
coefficient is a contradiction by itself. -/
def farkasGo : List KNode → List Int → Lin → Bool → Bool
  | [], [], acc, strict => acc.coefs.isEmpty && (decide (acc.const > 0) || (acc.const == 0 && strict))
  | p :: ps, c :: cs, acc, strict =>
    match p with
    | .const v => if c != 0 then !v else farkasGo ps cs acc strict
    | .le t => if c < 0 then false else farkasGo ps cs (acc.add (t.smul c)) strict
    | .lt t => if c < 0 then false else farkasGo ps cs (acc.add (t.smul c)) (strict || decide (c > 0))
    | .eq t true => farkasGo ps cs (acc.add (t.smul c)) strict
    | _ => false
  | _, _, _, _ => false

def farkasOk (premises : List KNode) (coeffs : Array Int) : Bool :=
  farkasGo premises coeffs.toList (Lin.num 0) false

/-- The key ids of a clause's literals; none if a literal is out of range. -/
def clauseKeys (inf : Array Info) (tab : Tab) (lits : Array Int) : Option (List Nat) :=
  lits.toList.mapM (litKey inf tab)

/-- The premises of a lemma: the complements of its literals' keys. -/
def premisesOf (inf : Array Info) (tab : Tab) (lits : Array Int) : Option (List KNode) :=
  lits.toList.mapM fun l => (litKey inf tab l).bind fun k => tab.nodes[tab.negOf k]?

/-- A lemma refuting its premises in two cases of its one disequality premise `t ≠ 0`:
`t < 0` and `-t < 0`. -/
def splitOk (premises : List KNode) (below above : Array Int) : Bool :=
  let isDiseq := fun (k : KNode) => match k with | .eq _ false => true | _ => false
  match premises.findIdx? isDiseq with
  | none => false
  | some i =>
    if (premises.drop (i + 1)).any isDiseq then false
    else match premises[i]? with
      | some (.eq t false) =>
        farkasOk (premises.set i (normLt t)) below &&
        farkasOk (premises.set i (normLt t.neg)) above
      | _ => false

/-! ## Congruence

An application is valued by its function symbol at the values of its arguments (`value`), so two
applications of one symbol to equal arguments are equal. The linear forms do not know it: an
application is a variable of its own there. The step below is the one place that relates an
application to its arguments. -/

/-- A formula node whose value is `(0, b)`, `b` its truth value, whatever is below it: every
kind of formula but `ite`. An `ite` has the value of a branch, and nothing says that a branch is
a formula: `ite p x q` with a term `x` has the key of a formula and, where `p` holds, the value
of `x`. -/
def Node.isProp : Node → Bool
  | .bv | .pred .. | .tt | .ff | .not _ | .and _ | .or _ | .imp _ _ | .iff _ _ | .xor _ _
  | .le _ _ | .lt _ _ | .ge _ _ | .gt _ _ | .eq _ _ | .distinct _ => true
  | _ => false

/-- Whether key `k` is true when the keys `ts` are: the constant `true`, or one of them. -/
def keyTrue (tab : Tab) (ts : List Nat) (k : Nat) : Bool :=
  tab.nodes[k]? == some (.const true) || ts.contains k

/-- Remove one double negation only when the underlying node has no numeric component. -/
def iteBranch (g : Array Node) (n : Nat) : Nat :=
  match g[n]? with
  | some (.not m) =>
    match g[m]? with
    | some (.not p) =>
      if m < n && p < m && (g[p]?.any Node.isProp) then p else n
    | _ => n
  | _ => n

/-- An `ite` with a negated guard has the same value as the `ite` with the original guard
and swapped branches. Compare branch nodes up to `iteBranch`, not by their truth keys. -/
def iteSpelling (g : Array Node) (n : Nat) : Option (Nat × Nat × Nat) :=
  match g[n]? with
  | some (.ite c a b) =>
    if c < n && a < n && b < n then
      match g[c]? with
      | some (.not p) => if p < c then some (p, iteBranch g b, iteBranch g a) else none
      | _ => some (c, iteBranch g a, iteBranch g b)
    else none
  | _ => none

/-- Two `ite` nodes with the same spelling denote the same full value. -/
def iteArgsEq (g : Array Node) (x y : Nat) : Bool :=
  match iteSpelling g x with
  | some s => iteSpelling g y == some s
  | none => false

/-- Whether the nodes `x` and `y` are formulas with one truth value when the keys `ts` are true:
they have one key (`x = y` and `y = x`), or both keys are true (one of `ts`, or the constant),
or the complements of both are. Then they have one value, as an application reads its
arguments: the number part of both is 0 (`Node.isProp`). -/
def propsEq (g : Array Node) (inf : Array Info) (tab : Tab) (ts : List Nat) (x y : Nat) : Bool :=
  match g[x]?, g[y]?, inf[x]?, inf[y]? with
  | some nx, some ny, some ix, some iy =>
    nx.isProp && ny.isProp &&
      (ix.key == iy.key || (keyTrue tab ts ix.key && keyTrue tab ts iy.key) ||
        (keyTrue tab ts (tab.negOf ix.key) && keyTrue tab ts (tab.negOf iy.key)))
  | _, _, _, _ => false

/-- Whether the arguments `xs` of the application at node `na` and `ys` of the one at node `nb`
are equal pairwise when the premises `ps` hold, whose key ids are `ts`: a pair is one node
twice, or two terms with linear forms that are equal as they stand or by a premise (the key of
their equality is `true` or one of `ps`), or two formulas with one truth value (`propsEq`). An
argument has to be below its application, as `value` reads it. Arguments without linear
forms can also be two `ite` nodes with equivalent spellings (`iteArgsEq`). -/
def argsEq (g : Array Node) (inf : Array Info) (tab : Tab) (ps : List KNode) (ts : List Nat)
    (na nb : Nat) : List Nat → List Nat → Bool
  | [], [] => true
  | x :: xs, y :: ys =>
    x < na && y < nb &&
    (x == y ||
      match inf[x]?.bind (·.lin), inf[y]?.bind (·.lin) with
      | some lx, some ly =>
        let k := normEq (lx.diff ly) true
        k == .const true || ps.contains k
      | _, _ => propsEq g inf tab ts x y || iteArgsEq g x y) &&
    argsEq g inf tab ps ts na nb xs ys
  | _, _ => false

/-- Whether `l` is the conclusion of a congruence from the premises `ps`, whose key ids are
`ts`: the positive literal of an equality node over two applications of one function symbol,
both Int-valued or both not, whose arguments are equal pairwise under the premises. -/
def congrLit (g : Array Node) (inf : Array Info) (tab : Tab) (ps : List KNode) (ts : List Nat)
    (l : Int) : Bool :=
  let e := l.natAbs - 1
  decide (l > 0) &&
    match g[e]? with
    | some (.eq a b) =>
      a < e && b < e &&
        match g[a]?, g[b]? with
        | some (.app f i xs), some (.app f' i' ys) =>
          f == f' && i == i' && argsEq g inf tab ps ts a b xs.toList ys.toList
        | _, _ => false
    | _ => false

/-! ## Equality chains

Transitivity: `x = t1`, `t1 = t2`, ..., `tk = y` give `x = y`. Each link is a pair that `argsEq`
would accept as one argument pair: one node twice, linear forms equal as they stand or by a
premise, or formulas with one truth value. The path is found by a search in the checker
(`chainPath`), which needs no proof: whatever path it returns is checked link by link
(`linksEq`). -/

/-- Whether the nodes `x` and `y` have one value when the premises `ps` hold, whose key ids are
`ts`: the single-pair test from `argsEq`, without application bounds or the `iteArgsEq`
alternative. -/
def nodesEq (g : Array Node) (inf : Array Info) (tab : Tab) (ps : List KNode) (ts : List Nat)
    (x y : Nat) : Bool :=
  x == y ||
    match inf[x]?.bind (·.lin), inf[y]?.bind (·.lin) with
    | some lx, some ly =>
      let k := normEq (lx.diff ly) true
      k == .const true || ps.contains k
    | _, _ => propsEq g inf tab ts x y

/-- Whether the path from `x` through the nodes `ms` to `y` has equal neighbours (`nodesEq`). -/
def linksEq (g : Array Node) (inf : Array Info) (tab : Tab) (ps : List KNode) (ts : List Nat) :
    Nat → List Nat → Nat → Bool
  | x, [], y => nodesEq g inf tab ps ts x y
  | x, m :: ms, y => nodesEq g inf tab ps ts x m && linksEq g inf tab ps ts m ms y

/-- The equalities between nodes that the complement of a clause asserts: an edge `(a, b)` for
each negative literal of an equality node `a = b`. -/
def chainEdges (g : Array Node) (lits : List Int) : List (Nat × Nat) :=
  lits.filterMap fun (l : Int) =>
    if l < 0 then
      match (g[l.natAbs - 1]? : Option Node) with
      | some (.eq a b) => some (a, b)
      | _ => none
    else none

/-- The neighbours of node `n` over `edges`, either way. -/
def edgeNbrs (edges : List (Nat × Nat)) (n : Nat) : List Nat :=
  edges.filterMap fun (a, b) => if a == n then some b else if b == n then some a else none

/-- Breadth-first search for `y` from the queue, over the neighbours `nbrs` gives. Each entry
of the queue is a node and the path to it, reversed and with the node itself; `seen` are the
nodes queued so far. -/
def chainSearch (nbrs : Nat → List Nat) (y : Nat) :
    Nat → List (Nat × List Nat) → List Nat → Option (List Nat)
  | 0, _, _ => none
  | _, [], _ => none
  | fuel + 1, (n, back) :: queue, seen =>
    if n == y then some back.reverse
    else
      let fresh := (nbrs n).eraseDups.filter (!seen.contains ·)
      chainSearch nbrs y fuel (queue ++ fresh.map fun m => (m, m :: back)) (seen ++ fresh)

/-- The nodes strictly between `x` and `y` on a shortest path, if one is found: first over
`edges` alone, then also between any two sides of `edges` (and `y`) that `eq` says are equal, a
link such as `y + 1` to `z` under the premise `y = z - 1`. Not trusted: `chainLit` checks what
it returns. -/
def chainPath (eq : Nat → Nat → Bool) (edges : List (Nat × Nat)) (x y : Nat) :
    Option (List Nat) :=
  let fuel := 2 * edges.length + 4
  let strip := fun (p : List Nat) => (p.drop 1).dropLast
  match chainSearch (edgeNbrs edges) y fuel [(x, [x])] [x] with
  | some p => some (strip p)
  | none =>
    let sides := (y :: edges.flatMap fun (a, b) => [a, b]).eraseDups
    (chainSearch (fun n => edgeNbrs edges n ++ sides.filter (eq n)) y fuel [(x, [x])] [x]).map strip

/-- `nodesEq` on terms for the search, with the premises in a hash set: one pair costs one
normal form and one lookup, not a pass over the premises. Not trusted. -/
def nodesEqFast (inf : Array Info) (pset : Std.HashSet KNode) (x y : Nat) : Bool :=
  x == y ||
    match inf[x]?.bind (·.lin), inf[y]?.bind (·.lin) with
    | some lx, some ly =>
      let k := normEq (lx.diff ly) true
      k == .const true || pset.contains k
    | _, _ => false

/-- Whether `l` is the conclusion of an equality chain under the premises `ps`, whose key ids are
`ts`: the positive literal of an equality node whose sides are linked by a path of nodes with
equal neighbours (`linksEq`). The path is the one `chainPath` finds over `edges`, with `pset`
the premises for its test (or none: the sides equal directly). -/
def chainLit (g : Array Node) (inf : Array Info) (tab : Tab) (ps : List KNode) (ts : List Nat)
    (pset : Std.HashSet KNode) (edges : List (Nat × Nat)) (l : Int) : Bool :=
  let e := l.natAbs - 1
  decide (l > 0) &&
    match g[e]? with
    | some (.eq a b) =>
      a < e && b < e &&
        linksEq g inf tab ps ts a ((chainPath (nodesEqFast inf pset) edges a b).getD []) b
    | _ => false

/-! ## Arrays

An array is read through two function symbols, a `select` and a `store`. That an interpretation
makes them satisfy the two read-over-write axioms is a formula node of the graph (`Node.arr`,
`ReadOverWrite`), true or false like any other, which a certificate asserts. The step below
names such an assertion and checks that its clause is an instance of one of the two axioms for
that pair of symbols. -/

/-- Whether the arguments `xs` of the application at node `na` and `ys` of the one at node `nb`
differ at some position when the premises `ps` hold: two terms with linear forms whose
disequality is the constant `true` (two numerals, `x` and `x + 1`) or one of `ps`. -/
def argsDiff (inf : Array Info) (ps : List KNode) (na nb : Nat) : List Nat → List Nat → Bool
  | x :: xs, y :: ys =>
    (x < na && y < nb &&
      match inf[x]?.bind (·.lin), inf[y]?.bind (·.lin) with
      | some lx, some ly =>
        let k := normEq (lx.diff ly) false
        k == .const true || ps.contains k
      | _, _ => false) || argsDiff inf ps na nb xs ys
  | _, _ => false

/-- Whether node `y` is a term with an integer-valued linear form. -/
def intValued (inf : Array Info) (y : Nat) : Bool :=
  match inf[y]?.bind (·.lin) with
  | some l => l.isInt
  | none => false

/-- The parts of a read of a written array at node `x`: `x` is `sel [s, js..]`, Int-valued or
not, with `s` below it, and `s` is the Int-valued `sto [a, is.., v]`. -/
def readOfStore (g : Array Node) (sel sto x : Nat) :
    Option (Bool × Nat × List Nat × Nat × List Nat × Nat) :=
  match g[x]? with
  | some (.app f isInt xs) =>
    match xs.toList with
    | s :: js =>
      match g[s]? with
      | some (.app f' true ys) =>
        match ys.toList with
        | a :: rest =>
          match rest.getLast? with
          | some v =>
            if f == sel && f' == sto && decide (s < x) then some (isInt, s, js, a, rest.dropLast, v)
            else none
          | none => none
        | [] => none
      | _ => none
    | [] => none
  | _ => none

/-- Whether the nodes `x` and `y`, the sides of the equality node `e`, are equal by a
read-over-write axiom of `sel` and `sto` when the premises `ps` hold, whose key ids are `ts`:
`x` is `sel [s, js..]` with `s = sto [a, is.., v]`, and either
- the indices `js` are the indices `is` (pairwise, as `argsEq` compares arguments) and `y` is
  the value `v` (one node, or equal by `argsEq`); under an Int-valued read, which is rounded
  down, `y` has to be integer-valued; or
- `y` is `sel [a', js'..]`, Int-valued as `x` is, with `a'` the array `a` and `js'` the indices
  `js` (by `argsEq`), and `is` and `js` differ at some position (`argsDiff`). -/
def readOk (g : Array Node) (inf : Array Info) (tab : Tab) (ps : List KNode) (ts : List Nat)
    (sel sto e x y : Nat) : Bool :=
  match readOfStore g sel sto x with
  | some (isInt, s, js, a, is, v) =>
    (argsEq g inf tab ps ts s x is js && argsEq g inf tab ps ts e s [y] [v] &&
      (!isInt || intValued inf y)) ||
    match g[y]? with
    | some (.app f2 isInt2 zs) =>
      match zs.toList with
      | a2 :: js2 =>
        f2 == sel && isInt2 == isInt && argsEq g inf tab ps ts y s [a2] [a] &&
          argsEq g inf tab ps ts y x js2 js && argsDiff inf ps s x is js
      | [] => false
    | _ => false
  | none => false

/-- Whether `l` is an instance of a read-over-write axiom of `sel` and `sto` under the premises
`ps`, whose key ids are `ts`: the positive literal of an equality node whose sides, in either
order, are a read of a written array and what the axiom says it is (`readOk`). -/
def storeLit (g : Array Node) (inf : Array Info) (tab : Tab) (ps : List KNode) (ts : List Nat)
    (sel sto : Nat) (l : Int) : Bool :=
  let e := l.natAbs - 1
  decide (l > 0) &&
    match g[e]? with
    | some (.eq a b) =>
      a < e && b < e &&
        (readOk g inf tab ps ts sel sto e a b || readOk g inf tab ps ts sel sto e b a)
    | _ => false

/-! ## Products

A product of terms is a node of the graph, valued by the product of its factors' values
(`Node.prod`). The linear forms do not know it: a product is a variable of its own there. The
step below is the one place that relates a product to its factors: an equality `P = 0` times a
term `T` is the equality `P * T = 0`, where each term `c * a` of `P` times `T` is `c` times
the product node of the factors of `a` and of `T`, and the constant of `P` times `T` is linear
in `T`. The step names `T` and those product nodes; the checker makes no node. -/

/-- The factors of term node `a`: the children of a product node, each below it (as `value`
reads them); of any other node, the node itself. -/
def factors (g : Array Node) (a : Nat) : List Nat :=
  match g[a]? with
  | some (.prod xs) => if xs.toList.all (fun c => decide (c < a)) then xs.toList else [a]
  | _ => [a]

/-- `acc` and, for each term `c * v` of the coefficient list and its node `w` of `ws`, `c`
times the linear form of `w`, when `w` is the product of the node of `v` and the term node
`t`: `v` is the integer variable of a node with an integer-valued linear form (so that the
variable is the node's value), `w` has a linear form without a denominator, and the factors of
`w` are those of the node of `v` and those of `t`, in any order. -/
def prodLin (g : Array Node) (inf : Array Info) (t : Nat) :
    List (Nat × Int) → List Nat → Lin → Option Lin
  | [], [], acc => some acc
  | (v, c) :: cs, w :: ws, acc =>
    match inf[w]?.bind (·.lin) with
    | some fw =>
      if v % 2 == 0 && intValued inf (v / 2) && fw.den == 1 &&
          (factors g w).isPerm (factors g (v / 2) ++ factors g t)
      then prodLin g inf t cs ws (acc.add (fw.lin.smul c)) else none
    | none => none
  | _, _, _ => none

/-- Whether the clause with the key ids `ks` holds when its premises `ps` do, by a premise
`P = 0` multiplied by the term node `t`: `t` has a linear form `T` without a denominator, `ws`
are the product nodes of the terms of `P` and `t` (`prodLin`), and one of `ks` is the key of
`Σ c * w + const * T = 0`. -/
def prodOk (g : Array Node) (inf : Array Info) (tab : Tab) (ps : List KNode) (ks : List Nat)
    (t : Nat) (ws : List Nat) : Bool :=
  match inf[t]?.bind (·.lin) with
  | some ft =>
    ft.den == 1 && ps.any fun p => match p with
      | .eq P true =>
        match prodLin g inf t P.coefs ws (ft.lin.smul P.const) with
        | some total => ks.any fun i => tab.nodes[i]? == some (normEq total true)
        | none => false
      | _ => false
  | none => false

/-- Whether every product node has a linear form: each of its factors is integer-valued, and
so is the product. A product with any other factor is no term of the checker's: its theorem is
about rational values of the Real terms, which loses nothing for linear constraints, and `u * u
= 2` has a real solution and no rational one. `check` accepts no certificate with such a
node. -/
def productsInt (g : Array Node) (inf : Array Info) : Bool :=
  (g.foldl (fun (st : Bool × Nat) node =>
    (st.1 && (match node, inf[st.2]? with
      | .prod _, some i => i.lin.isSome
      | .prod _, none => false
      | _, _ => true), st.2 + 1)) (true, 0)).1

/-- A clause under a partial assignment of nodes. -/
inductive Status where
  | sat | conflict | unit (l : Int) | open
  deriving Repr, DecidableEq

/-- The status of the clause `c` under `asg`; `acc` is the one open literal met so far. -/
def classify (asg : Std.HashMap Nat Bool) : List Int → Option Int → Status
  | [], none => .conflict
  | [], some l => .unit l
  | l :: ls, acc =>
    match asg[l.natAbs - 1]? with
    | some v => if v == decide (l > 0) then .sat else classify asg ls acc
    | none => match acc with
      | none => classify asg ls (some l)
      | some _ => .open

/-- Unit propagation through the hint clauses in order: each must be unit (its open literal
is then set) or conflicting (success). -/
def rupGo (db : Array (Option (Array Int))) (asg : Std.HashMap Nat Bool) : List Nat → Bool
  | [] => false
  | h :: hs =>
    match db[h]? with
    | some (some c) =>
      match classify asg c.toList none with
      | .conflict => true
      | .unit l => rupGo db (asg.insert (l.natAbs - 1) (decide (l > 0))) hs
      | _ => false
    | _ => false

/-- Reverse unit propagation: the complement of `lits`, then the hints. -/
def rupOk (db : Array (Option (Array Int))) (lits : Array Int) (hints : Array Nat) : Bool :=
  rupGo db (lits.foldl (fun asg l => asg.insert (l.natAbs - 1) (!decide (l > 0))) {}) hints.toList

structure Result where
  empty : Bool
  checked : Nat
  failed : Nat
  obligations : Array (Array Int)
  deriving Repr

/-- The keys whose disjunction implies a clause: its keys, and the members of its disjunctions. -/
def target (tab : Tab) (ks : List Nat) : List Nat :=
  ks ++ ks.flatMap fun k => match (tab.nodes[k]? : Option KNode) with
    | some (.or ms) => ms.toList.filter (· < k)
    | _ => []

/-! ## The conjuncts of an assertion

The clause of an input-clause step is usually a conjunct of its assertion: the conjunct's key
is one of the clause's, or the conjunct is a disjunction of some of them. `implies` finds it by
walking the conjunction, which costs the position of the conjunct at every step; the index
below finds it by its key. The index is a cache, like `Tab.idx`: `conjunctOf` checks every
answer against the key table, and the soundness proof is for any index. -/

/-- A way from a key up to an assertion's key: each entry is a conjunction and the position in
it of the key before (for the first entry: of the key the way starts from). -/
abbrev Way := List (Nat × Nat)

/-- (assertion key, key `t`) to the conjuncts of the assertion, through nested conjunctions,
that are `t` or a disjunction with the member `t`, each with its way up, and their number. -/
abbrev Conjuncts := Std.HashMap (Nat × Nat) (Nat × List (Nat × Way))

/-- Whether `way` leads from key `m` up to key `root`. -/
def conjunctOf (tab : Tab) (root : Nat) : Nat → Way → Bool
  | m, [] => m == root
  | m, (p, j) :: way =>
    match (tab.nodes[p]? : Option KNode) with
    | some (.and ms) => ms[j]? == some m && conjunctOf tab root p way
    | _ => false

/-- Enter a conjunct of `root`, with its way up, under key `t`. -/
def Conjuncts.add (idx : Conjuncts) (root t : Nat) (e : Nat × Way) : Conjuncts :=
  idx.alter (root, t) fun
    | some (n, l) => some (n + 1, e :: l)
    | none => some (1, [e])

/-- An index in the making: the index, the keys entered for the assertion in work, and the
number of entries made so far. -/
abbrev Entered := Conjuncts × Std.HashSet Nat × Nat

/-- Enter the members of conjunction `k`, which `way` leads from up to `root`; nested
conjunctions at most `fuel` levels deep. Keys share members, and a key is entered once for a
root, with the first way found: a conjunction that several ways lead to is not entered once
per way (the ways through `l` levels of a conjunction that holds the one below twice are
`2 ^ l`), and any one way is enough for `conjunctOf`. -/
def indexConjuncts (tab : Tab) (root : Nat) : Nat → Nat → Way → Entered → Entered
  | 0, _, _, st => st
  | fuel + 1, k, way, (idx, seen, n) =>
    match (tab.nodes[k]? : Option KNode) with
    | some (.and ms) => Id.run do
      let mut idx := idx
      let mut seen := seen
      let mut n := n
      let mut j := 0
      for m in ms do
        if !seen.contains m then
          seen := seen.insert m
          let e := (m, (k, j) :: way)
          idx := idx.add root m e
          n := n + 1
          match (tab.nodes[m]? : Option KNode) with
          | some (.or ds) =>
            for d in ds do idx := idx.add root d e
            n := n + ds.size
          | some (.and _) => (idx, seen, n) := indexConjuncts tab root fuel m e.2 (idx, seen, n)
          | _ => pure ()
        j := j + 1
      return (idx, seen, n)
    | _ => (idx, seen, n)

/-- The size of the key table: its keys and the members of its conjunctions and disjunctions.
The entries of one assertion in the index are at most this many and one. -/
def Tab.size (tab : Tab) : Nat :=
  tab.nodes.foldl (fun s k => match k with
    | .and ms => s + 1 + ms.size
    | .or ms => s + 1 + ms.size
    | _ => s + 1) 0

/-- Assertions are entered in the index while it holds at most this many times `Tab.size`
entries. Assertions that share no conjunct never reach it; assertions over one shared
conjunction would each enter it again (their number times its width). -/
def indexFactor : Nat := 4

/-- The index of the conjuncts of the asserted conjunctions, in the order of the assertions,
up to `indexFactor * tab.size` entries: an assertion past that is left to `implies`. -/
def conjunctIndex (c : Cert) (inf : Array Info) (tab : Tab) : Conjuncts :=
  let budget := indexFactor * tab.size
  (c.assertions.foldl (fun (st : Conjuncts × Nat) a =>
    match inf[a]? with
    | some i =>
      match (tab.nodes[i.key]? : Option KNode) with
      | some (.and _) =>
        if st.2 > budget || st.1.contains (i.key, i.key) then st
        else
          let (idx, _, n) := indexConjuncts tab i.key tab.nodes.size i.key []
            (st.1.add i.key i.key (i.key, []), {}, st.2 + 1)
          (idx, n)
      | _ => st
    | none => st) ({}, 0)).1

/-- Whether an indexed conjunct of key `k` is one of the keys `tgt` or implies their disjunction.
The conjuncts entered under the key with the fewest are tried first: a disjunction is entered
under each of its members, and one member may be shared by many (a guard). -/
def viaConjunct (idx : Conjuncts) (tab : Tab) (tgt : List Nat) (k : Nat) : Bool :=
  ((tgt.filterMap fun t => idx[(k, t)]?).mergeSort fun a b => a.1 ≤ b.1).any fun e =>
    e.2.any fun (m, way) => (tgt.contains m || implies tab tgt m) && conjunctOf tab k m way

/-- Check one step against the clauses so far. An input clause is looked up among the conjuncts
of its assertion first; `implies` on the whole assertion decides when that finds nothing. -/
def stepOk (idx : Conjuncts) (c : Cert) (inf : Array Info) (tab : Tab) (db : Array (Option (Array Int))) :
    Step → Bool
  | .assume _ i lits =>
    match c.assertions[i]?.bind (inf[·]?), clauseKeys inf tab lits with
    | some a, some ks =>
      let tgt := target tab ks
      viaConjunct idx tab tgt a.key || implies tab tgt a.key
    | _, _ => false
  | .defn _ n lits =>
    match inf[n]?, clauseKeys inf tab lits with
    | some a, some ks => implies tab (target tab ks) a.defn
    | _, _ => false
  | .taut _ lits => match clauseKeys inf tab lits with
    | some ks => valid tab validFuel ks
    | none => false
  | .farkas _ lits cs => match premisesOf inf tab lits with
    | some ps => farkasOk ps cs
    | none => false
  | .split _ lits b a => match premisesOf inf tab lits with
    | some ps => splitOk ps b a
    | none => false
  | .rup _ lits hints => rupOk db lits hints
  | .congr _ lits => match premisesOf inf tab lits, clauseKeys inf tab lits with
    | some ps, some ks => lits.toList.any (congrLit c.nodes inf tab ps (ks.map tab.negOf))
    | _, _ => false
  | .chain _ lits => match premisesOf inf tab lits, clauseKeys inf tab lits with
    | some ps, some ks =>
      let edges := chainEdges c.nodes lits.toList
      let pset := ps.foldl (·.insert ·) ({} : Std.HashSet KNode)
      lits.toList.any (chainLit c.nodes inf tab ps (ks.map tab.negOf) pset edges)
    | _, _ => false
  | .store _ i lits =>
    match c.assertions[i]?.bind (c.nodes[·]?), premisesOf inf tab lits, clauseKeys inf tab lits with
    | some (.arr sel sto), some ps, some ks =>
      lits.toList.any (storeLit c.nodes inf tab ps (ks.map tab.negOf) sel sto)
    | _, _, _ => false
  | .prod _ lits t ws => match premisesOf inf tab lits, clauseKeys inf tab lits with
    | some ps, some ks => prodOk c.nodes inf tab ps ks t ws.toList
    | _, _ => false
  | .obligation _ _ => true
  | .unjustified _ _ => false

/-- Check the steps in order against the clauses so far (`none`: a step that failed); stop at
the first checked empty clause. -/
def checkGo (idx : Conjuncts) (c : Cert) (inf : Array Info) (tab : Tab) :
    List Step → Array (Option (Array Int)) → Result → Result
  | [], _, r => r
  | s :: ss, db, r =>
    if s.id != db.size then { r with failed := r.failed + 1 }
    else if stepOk idx c inf tab db s then
      let r := { r with
        checked := r.checked + 1
        obligations := match s with
          | .obligation _ lits => r.obligations.push lits
          | _ => r.obligations }
      if s.lits.isEmpty then { r with empty := true }
      else checkGo idx c inf tab ss (db.push (some s.lits)) r
    else checkGo idx c inf tab ss (db.push none) { r with failed := r.failed + 1 }

/-- Check a certificate: its steps in order, when its product nodes are integer-valued
(`productsInt`); with any other product no step is looked at, and all count as failed. -/
def check (c : Cert) : Result :=
  let (inf, tab) := infos c.nodes
  if productsInt c.nodes inf then
    checkGo (conjunctIndex c inf tab) c inf tab c.steps.toList #[] { empty := false, checked := 0, failed := 0, obligations := #[] }
  else { empty := false, checked := 0, failed := c.steps.size, obligations := #[] }

end Z3Checker
