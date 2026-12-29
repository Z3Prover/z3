module Z3.Arith.Real.RewriteConsecutive

open Z3.Ast.Syntax
module A = Z3.Arith.Linear.Syntax
module D = Z3.Ast.Scope
module R = Z3.Proof.Clause
module RL = Z3.Arith.Real.Semantics
module S = Z3.Datatype.Signature
module T = Z3.Semantics.Core
module V = Z3.Datatype.Value

let offset (n:int) (e:expr) : option expr =
  match e with
  | App f [x; one] ->
    if get_sort e = A.int_s && A.operation_of f [x; one] = Some A.Add &&
       A.numeral one = Some (n, 1)
    then Some x else None
  | _ -> None

let consecutive (e:expr) : option expr =
  match e with
  | App f [x; y] ->
    if get_sort e <> A.int_s || A.operation_of f [x; y] <> Some A.Mul then None
    else if offset 1 x = Some y || offset (-1) x = Some y then Some y
    else if offset 1 y = Some x || offset (-1) y = Some x then Some x
    else None
  | _ -> None

let check (a b:expr) : bool =
  Some? (expression_budget 256 a) && Some? (expression_budget 256 b) &&
  b = R.true_expr &&
  (match A.comparison a with
   | Some (A.Ge, e, zero) ->
     A.numeral zero = Some (0, 1) && Some? (consecutive e)
   | _ -> false)

val lemma_check (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                (reals:RL.carrier base) (scope:list sort)
                (rho:V.environment base (S.signature s) scope) (a b:expr)
  : Lemma (requires RL.real_laws s bc model other reals /\ D.scoped scope a /\ D.scoped scope b /\
                    check a b)
          (ensures T.evaluate_at s bc model other scope rho a == T.evaluate_at s bc model other scope rho b)
