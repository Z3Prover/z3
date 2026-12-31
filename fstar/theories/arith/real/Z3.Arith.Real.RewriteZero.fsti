module Z3.Arith.Real.RewriteZero

open Z3.Ast.Syntax
open Z3.Ast.Tags
open FStar.Real
module A = Z3.Arith.Linear.Syntax
module D = Z3.Ast.Scope
module PW = Z3.Arith.RewritePolynomial
module RL = Z3.Arith.Real.Semantics
module S = Z3.Datatype.Signature
module T = Z3.Semantics.Core
module V = Z3.Datatype.Value

let binary (name:string) (tag:decl_kind) (x y:expr) : expr =
  App { decl_name = name; domain = [get_sort x; get_sort y]; range = get_sort x;
        interp = Some tag; int_params = [] } [x; y]

let product (x y:expr) : expr = binary "*" op_arith_mul x y
let squares (x y:expr) : expr = binary "+" op_arith_add (product x x) (product y y)

let zero_operand (e:expr) : option expr =
  match A.comparison e with
  | Some (A.Eq, x, c) -> if A.numeral c = Some (0, 1) then Some x else None
  | _ -> None

let endpoints (e:expr) : option (bool & expr & expr) =
  match e with
  | App f [a; b] ->
    let conjunction =
      f = { decl_name = "and"; domain = [bool_sort; bool_sort]; range = bool_sort;
            interp = Some op_and; int_params = [] } in
    let disjunction =
      f = { decl_name = "or"; domain = [bool_sort; bool_sort]; range = bool_sort;
            interp = Some op_or; int_params = [] } in
    if not (conjunction || disjunction) then None
    else (match zero_operand a, zero_operand b with
          | Some x, Some y -> Some (conjunction, x, y)
          | _, _ -> None)
  | _ -> None

let check (a b:expr) : bool =
  Some? (expression_budget 256 a) && Some? (expression_budget 256 b) &&
  (match A.comparison a, endpoints b with
   | Some (r, e, c), Some (conjunction, x, y) ->
     A.numeral c = Some (0, 1) &&
     get_sort x = get_sort e && get_sort y = get_sort e &&
     (if conjunction then (r = A.Eq || r = A.Le) && PW.check e (squares x y)
      else r = A.Eq && PW.check e (product x y))
   | _, _ -> false)

val lemma_binary (scope:list sort) (v:expr -> real) (name:string) (tag:decl_kind) (x y:expr)
  : Lemma (requires PW.faithful scope v /\ D.scoped scope x /\ D.scoped scope y /\
                    A.numeric_sort (get_sort x) /\ get_sort x == get_sort y /\
                    ((name == "*" /\ tag == op_arith_mul) \/
                     (name == "+" /\ tag == op_arith_add)))
          (ensures D.scoped scope (binary name tag x y) /\
                   get_sort (binary name tag x y) == get_sort x /\
                   v (binary name tag x y) ==
                     (if name = "*" then v x *. v y else v x +. v y))

val lemma_endpoints (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                    (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                    (reals:RL.carrier base) (scope:list sort)
                    (rho:V.environment base (S.signature s) scope)
                    (e:expr) (conjunction:bool) (x y:expr)
  : Lemma (requires RL.real_laws s bc model other reals /\ D.scoped scope e /\
                    endpoints e == Some (conjunction, x, y))
          (ensures D.scoped scope x /\ D.scoped scope y /\
                   A.numeric_sort (get_sort x) /\ A.numeric_sort (get_sort y) /\
                   get_sort e == bool_sort /\
                   (T.truth_at s bc model other scope rho e <==>
                    (if conjunction
                     then RL.numeric_at s bc model other reals scope rho x == 0.0R /\
                          RL.numeric_at s bc model other reals scope rho y == 0.0R
                     else RL.numeric_at s bc model other reals scope rho x == 0.0R \/
                          RL.numeric_at s bc model other reals scope rho y == 0.0R)))

val lemma_check (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                (reals:RL.carrier base) (scope:list sort)
                (rho:V.environment base (S.signature s) scope) (a b:expr)
  : Lemma (requires RL.real_laws s bc model other reals /\ D.scoped scope a /\ D.scoped scope b /\
                    check a b)
          (ensures T.evaluate_at s bc model other scope rho a == T.evaluate_at s bc model other scope rho b)
