module Z3.Arith.Real.RewriteProductSign

open Z3.Ast.Syntax
open Z3.Ast.Tags
module A = Z3.Arith.Linear.Syntax
module D = Z3.Ast.Scope
module PW = Z3.Arith.RewritePolynomial
module R = Z3.Proof.Clause
module RL = Z3.Arith.Real.Semantics
module RZ = Z3.Arith.Real.RewriteZero
module S = Z3.Datatype.Signature
module T = Z3.Semantics.Core
module V = Z3.Datatype.Value

let nonnegative (x c:expr) : expr =
  App { decl_name = ">="; domain = [get_sort x; get_sort c]; range = bool_sort;
        interp = Some op_arith_ge; int_params = [] } [x; c]

let same_signs (x y c:expr) : expr =
  R.mk_eq_expr (nonnegative x c) (nonnegative y c)

let different_signs (x y c:expr) : expr =
  R.mk_not_expr (same_signs x y c)

let sign_endpoints (negative:bool) (c e:expr) : option (expr & expr) =
  match e with
  | App f [n; zeros] ->
    (match RZ.endpoints zeros with
     | Some (false, x, y) ->
       if f = R.or_decl [n; zeros] &&
          n = (if negative then different_signs x y c else same_signs x y c)
       then Some (x, y) else None
     | _ -> None)
  | _ -> None

let endpoints (c e:expr) : option (expr & expr) = sign_endpoints true c e

let check (a b:expr) : bool =
  Some? (expression_budget 256 a) && Some? (expression_budget 256 b) &&
  (match A.comparison a with
   | Some (rel, e, c) ->
     (match sign_endpoints (rel = A.Le) c b with
      | Some (x, y) ->
        (rel = A.Le || rel = A.Ge) && A.numeral c = Some (0, 1) &&
        get_sort x = get_sort e && get_sort y = get_sort e &&
        PW.check e (RZ.product x y)
      | _ -> false)
   | _ -> false)

val lemma_check (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                (reals:RL.carrier base) (scope:list sort)
                (rho:V.environment base (S.signature s) scope) (a b:expr)
  : Lemma (requires RL.real_laws s bc model other reals /\ D.scoped scope a /\ D.scoped scope b /\
                    check a b)
          (ensures T.evaluate_at s bc model other scope rho a == T.evaluate_at s bc model other scope rho b)
