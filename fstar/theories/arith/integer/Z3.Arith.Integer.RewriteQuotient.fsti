module Z3.Arith.Integer.RewriteQuotient

open Z3.Ast.Syntax
module A = Z3.Arith.Linear.Syntax
module AR = Z3.Arith.Soundness
module D = Z3.Ast.Scope
module DV = Z3.Arith.Integer.DivisionSoundness
module I = Z3.Arith.Integer.Semantics
module RM = Z3.Arith.Integer.RewriteModular
module S = Z3.Datatype.Signature
module T = Z3.Semantics.Core
module V = Z3.Datatype.Value

let parts (e:expr) : option (expr & expr) =
  match e with
  | App f [n; d] -> if f = DV.quotient_decl then Some (n, d) else None
  | _ -> None

let sum_case (n d q tail:expr) : bool =
  match parts tail with
  | Some (r, e) -> d = e && AR.arithmetic_equivalent n (RM.witness_rhs r d q)
  | _ -> false

let shifted (a b:expr) : bool =
  match parts a, b with
  | Some (n, d), App f [x; y] ->
    I.classify f = I.Calculate A.Add &&
    (match A.numeral d with
     | Some (k, denominator) -> denominator = 1 && k <> 0 &&
       (sum_case n d x y || sum_case n d y x)
     | _ -> false)
  | _, _ -> false

let scale_factor (d e:expr) : option pos =
  match A.numeral d, A.numeral e with
  | Some (dv, dd), Some (ev, ed) ->
    if dd <> 1 || ed <> 1 || ev = 0 then None
    else
      let c = dv / ev in
      if c > 0 && dv = c * ev then Some c else None
  | _, _ -> None

let scaled (a b:expr) : bool =
  match parts a, parts b with
  | Some (n, d), Some (r, e) ->
    (match scale_factor d e with
     | Some c -> AR.arithmetic_equivalent n (RM.binary true (RM.literal c) r)
     | None -> false)
  | _, _ -> false

let forward (a b:expr) : bool = shifted a b || scaled a b

let check (a b:expr) : bool =
  Some? (expression_budget 256 a) && Some? (expression_budget 256 b) &&
  (forward a b || forward b a)

val lemma_check (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
    (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
    (a b:expr)
  : Lemma (requires DV.division_laws s bc model other /\ D.scoped [] a /\ D.scoped [] b /\ check a b)
          (ensures T.evaluate s bc model other a == T.evaluate s bc model other b)
