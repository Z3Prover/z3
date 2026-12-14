module Z3.Arith.Real.RewriteCastComparison

open Z3.Ast.Syntax
open Z3.Ast.Tags
module A = Z3.Arith.Linear.Syntax
module D = Z3.Ast.Scope
module PW = Z3.Arith.RewritePolynomial
module RC = Z3.Arith.Real.RewriteCast
module RL = Z3.Arith.Real.Semantics
module RZ = Z3.Arith.Real.RewriteZero
module S = Z3.Datatype.Signature
module T = Z3.Semantics.Core
module V = Z3.Datatype.Value

let negative_one : expr =
  App { decl_name = "numeral"; domain = []; range = A.int_s;
        interp = Some op_num_rational; int_params = [-1; 1] } []

let roundtrip (x:expr) : expr = RC.to_int (RC.to_real x)

let difference (x y:expr) : expr =
  RZ.binary "+" op_arith_add (roundtrip x) (RZ.product negative_one (roundtrip y))

let operands (e:expr) : option (A.relation & expr & expr) =
  match A.comparison e with
  | Some (r, App f [x], App g [y]) ->
    if f = RL.to_real_decl && g = RL.to_real_decl &&
       get_sort x = A.int_s && get_sort y = A.int_s
    then Some (r, x, y) else None
  | _ -> None

let check (scope:list sort) (a b:expr) : bool =
  Some? (expression_budget 256 a) && Some? (expression_budget 256 b) &&
  (match operands a, A.comparison b with
   | Some (r, x, y), Some (s, e, c) ->
     r = s && get_sort e = A.int_s && get_sort c = A.int_s &&
     A.numeral c = Some (0, 1) &&
     RC.check scope (roundtrip x) x && RC.check scope (roundtrip y) y &&
     PW.check e (difference x y)
   | _, _ -> false)

val lemma_check (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                (reals:RL.carrier base) (scope:list sort)
                (rho:V.environment base (S.signature s) scope) (a b:expr)
  : Lemma (requires RL.real_laws s bc model other reals /\ D.scoped scope a /\ D.scoped scope b /\
                    check scope a b)
          (ensures T.evaluate_at s bc model other scope rho a == T.evaluate_at s bc model other scope rho b)
