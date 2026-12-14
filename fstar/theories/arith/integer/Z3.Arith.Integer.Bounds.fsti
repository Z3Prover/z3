module Z3.Arith.Integer.Bounds

open Z3.Ast.Syntax
module S = Z3.Datatype.Signature
module V = Z3.Datatype.Value
module T = Z3.Semantics.Core
module D = Z3.Ast.Scope
module B = Z3.Bool.TruthTable
module LA = Z3.Arith.Linear.Syntax
module R = Z3.Proof.Clause
module NR = Z3.Quantifier.NnfReplay

let equation_sides (e:expr) : option (expr & expr) =
  match e with
  | App f [x; y] -> if f = R.eq_decl LA.int_s then Some (x, y) else None
  | _ -> None

let direct_bound (x y c:expr) : option bool =
  match LA.comparison c with
  | Some (rel, l, r) ->
    if get_sort l <> LA.int_s then None
    else if l = x && r = y then
      if rel = LA.Le then Some true else if rel = LA.Ge then Some false else None
    else if l = y && r = x then
      if rel = LA.Le then Some false else if rel = LA.Ge then Some true else None
    else None
  | None -> None

let check (equation bounds:expr) : bool =
  match equation_sides equation, bounds with
  | Some (x, y), App f [a; b] ->
    NR.shallow equation && NR.shallow bounds && T.classify f = T.Nary B.And &&
    (match direct_bound x y a, direct_bound x y b with
     | Some upper_a, Some upper_b -> upper_a <> upper_b
     | _ -> false)
  | _ -> false

val lemma_check (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                (equation bounds:expr)
  : Lemma (requires D.scoped [] equation /\ D.scoped [] bounds /\ check equation bounds)
          (ensures T.truth s bc model other equation == T.truth s bc model other bounds)
