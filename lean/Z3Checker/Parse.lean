/-
Copyright (c) 2026 Microsoft Corporation. All rights reserved.

Reading a `z3cert 1` certificate (format: `lean/checker/z3cert.py`). Parsing is not trusted
for soundness: whatever graph and steps it produces, the checker's theorem is about them.
-/
import Z3Checker.Check

namespace Z3Checker

private def ints (ws : List String) : Except String (Array Int) :=
  ws.foldlM (fun acc w => match w.toInt? with
    | some i => pure (acc.push i)
    | none => throw s!"not an integer: {w}") #[]

private def nats (ws : List String) : Except String (Array Nat) :=
  ws.foldlM (fun acc w => match w.toNat? with
    | some i => pure (acc.push i)
    | none => throw s!"not a natural number: {w}") #[]

/-- A rational `P` or `P/Q`. -/
private def rat (w : String) : Option Rat :=
  match w.splitOn "/" with
  | [p] => p.toInt?.map (fun k => (k : Rat))
  | [p, q] => match p.toInt?, q.toNat? with
    | some p, some q => if q == 0 then none else some (mkRat p q)
    | _, _ => none
  | _ => none

private def node (kind : String) (args : List String) : Except String Node := do
  if kind == "k" then
    match args with
    | [w] => match rat w with | some k => return .num k | none => throw "k: rational"
    | _ => throw "k: one argument"
  if kind == "*" then
    match args with
    | [k, a] => match rat k, a.toNat? with
      | some k, some a => return .mul k a
      | _, _ => throw "*: scale and node"
    | _ => throw "*: two arguments"
  if kind == "div" || kind == "mod" then
    -- a divisor 0 is not a node: SMT-LIB leaves `(div x 0)` open, and Lean's `x / 0` is 0
    match args.head?.bind (·.toNat?), args[1]?.bind (·.toInt?), (args.drop 2).map (·.toNat?) with
    | some a, some k, [] => if kind == "div" && k != 0 then return .idiv a k
    | some a, some k, [some d] => if kind == "mod" && k != 0 then return .imod a k d
    | _, _, _ => pure ()
    throw s!"{kind}: a node, a divisor that is not 0{if kind == "mod" then ", the node of the quotient" else ""}"
  let xs ← nats args
  if kind == "fi" || kind == "fr" || kind == "fb" then
    match xs.toList with
    | f :: ys => return if kind == "fb" then .pred f ys.toArray else .app f (kind == "fi") ys.toArray
    | [] => throw s!"{kind}: a function symbol"
  let one : Except String Nat := match xs.toList with | [a] => pure a | _ => throw s!"{kind}: one argument"
  let two : Except String (Nat × Nat) := match xs.toList with | [a, b] => pure (a, b) | _ => throw s!"{kind}: two arguments"
  match kind with
  | "iv" => pure .iv
  | "rv" => pure .rv
  | "bv" => pure .bv
  | "+" => pure (.add xs)
  | "-" => pure (.sub xs)
  | "~" => return .neg (← one)
  | "T" => pure .tt
  | "F" => pure .ff
  | "!" => return .not (← one)
  | "&" => pure (.and xs)
  | "|" => pure (.or xs)
  | "=>" => let (a, b) ← two; pure (.imp a b)
  | "<=>" => let (a, b) ← two; pure (.iff a b)
  | "xor" => let (a, b) ← two; pure (.xor a b)
  | "ite" => match xs.toList with | [c, a, b] => pure (.ite c a b) | _ => throw "ite: three arguments"
  | "<=" => let (a, b) ← two; pure (.le a b)
  | "<" => let (a, b) ← two; pure (.lt a b)
  | ">=" => let (a, b) ← two; pure (.ge a b)
  | ">" => let (a, b) ← two; pure (.gt a b)
  | "=" => let (a, b) ← two; pure (.eq a b)
  | "distinct" => pure (.distinct xs)
  | "arr" => let (sel, sto) ← two; pure (.arr sel sto)
  | "prod" => if xs.size ≥ 2 then pure (.prod xs) else throw "prod: two or more factors"
  | _ => throw s!"unknown node kind {kind}"

private def words (s : String) : List String := (s.splitOn " ").filter (· ≠ "")

def parse (text : String) : Except String Cert := do
  let lines := text.splitOn "\n"
  match lines with
  | [] => throw "empty certificate"
  | header :: rest =>
    if header.trimAscii.toString != "z3cert 1" then throw "not a z3cert 1 certificate"
    let mut cert : Cert := { nodes := #[], names := #[], assertions := #[], steps := #[] }
    let mut funs : Std.HashMap Nat String := {}
    for line in rest do
      if line.isEmpty then continue
      let sections := (line.splitOn " ; ").map words
      match sections with
      | ("n" :: i :: kind :: args) :: more =>
        if i.toNat? != some cert.nodes.size then throw s!"node out of order: {line}"
        let nd ← node kind (if kind == "iv" || kind == "rv" || kind == "bv" then [] else args)
        let symbol := match nd with
          | .app f _ _ | .pred f _ => some f
          | _ => none
        if let some f := symbol then
          -- one function number, one name (all the text after the first ` ; `): a congruence
          -- step identifies applications by the number
          let name := " ; ".intercalate (more.map (" ".intercalate ·))
          match funs[f]? with
          | some other => if other != name then throw s!"function {f} has the names {other} and {name}: {line}"
          | none => funs := funs.insert f name
        if kind == "iv" || kind == "rv" || kind == "bv" then
          cert := { cert with names := cert.names.push (cert.nodes.size, " ".intercalate args) }
        cert := { cert with nodes := cert.nodes.push nd }
      | ["A", a] :: _ =>
        match a.toNat? with
        | some a => cert := { cert with assertions := cert.assertions.push a }
        | none => throw s!"bad assertion: {line}"
      | (kind :: i :: first) :: more =>
        let some id := i.toNat? | throw s!"bad step id: {line}"
        let step ← match kind, more with
          | "a", [] => match first with
            | a :: lits => do
              let some a := a.toNat? | throw s!"bad assertion index: {line}"
              pure (Step.assume id a (← ints lits))
            | [] => throw s!"assume without assertion: {line}"
          | "d", [] => match first with
            | n :: lits => do
              let some n := n.toNat? | throw s!"bad node: {line}"
              pure (Step.defn id n (← ints lits))
            | [] => throw s!"definition without node: {line}"
          | "t", [] => pure (Step.taut id (← ints first))
          | "f", [cs] => pure (Step.farkas id (← ints first) (← ints cs))
          | "s", [b, a] => pure (Step.split id (← ints first) (← ints b) (← ints a))
          | "r", [hs] => pure (Step.rup id (← ints first) (← nats hs))
          | "c", [] => pure (Step.congr id (← ints first))
          | "e", [] => pure (Step.chain id (← ints first))
          | "w", [] => match first with
            | a :: lits => do
              let some a := a.toNat? | throw s!"bad assertion index: {line}"
              pure (Step.store id a (← ints lits))
            | [] => throw s!"array axiom without assertion: {line}"
          | "m", [named] => match (← nats named).toList with
            | t :: ws => pure (Step.prod id (← ints first) t ws.toArray)
            | [] => throw s!"product step without a term: {line}"
          | "o", _ => pure (Step.obligation id (← ints first))
          | "x", _ => pure (Step.unjustified id (← ints first))
          | _, _ => throw s!"unknown step: {line}"
        cert := { cert with steps := cert.steps.push step }
      | _ => throw s!"unreadable line: {line}"
    return cert

end Z3Checker
