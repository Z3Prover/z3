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
  | obligation (id : Nat) (lits : Array Int)
  | unjustified (id : Nat) (lits : Array Int)
  deriving Repr, Inhabited

def Step.lits : Step → Array Int
  | .assume _ _ l | .defn _ _ l | .taut _ l | .farkas _ l _ | .split _ l _ _ | .rup _ l _ | .obligation _ l
  | .unjustified _ l => l

def Step.id : Step → Nat
  | .assume i _ _ | .defn i _ _ | .taut i _ | .farkas i _ _ | .split i _ _ _ | .rup i _ _ | .obligation i _
  | .unjustified i _ => i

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

/-- Check one step against the clauses so far. -/
def stepOk (c : Cert) (inf : Array Info) (tab : Tab) (db : Array (Option (Array Int))) : Step → Bool
  | .assume _ i lits =>
    match c.assertions[i]?.bind (inf[·]?), clauseKeys inf tab lits with
    | some a, some ks => implies tab (target tab ks) a.key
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
  | .obligation _ _ => true
  | .unjustified _ _ => false

/-- Check the steps in order against the clauses so far (`none`: a step that failed); stop at
the first checked empty clause. -/
def checkGo (c : Cert) (inf : Array Info) (tab : Tab) :
    List Step → Array (Option (Array Int)) → Result → Result
  | [], _, r => r
  | s :: ss, db, r =>
    if s.id != db.size then { r with failed := r.failed + 1 }
    else if stepOk c inf tab db s then
      let r := { r with
        checked := r.checked + 1
        obligations := match s with
          | .obligation _ lits => r.obligations.push lits
          | _ => r.obligations }
      if s.lits.isEmpty then { r with empty := true }
      else checkGo c inf tab ss (db.push (some s.lits)) r
    else checkGo c inf tab ss (db.push none) { r with failed := r.failed + 1 }

def check (c : Cert) : Result :=
  let (inf, tab) := infos c.nodes
  checkGo c inf tab c.steps.toList #[] { empty := false, checked := 0, failed := 0, obligations := #[] }

end Z3Checker
