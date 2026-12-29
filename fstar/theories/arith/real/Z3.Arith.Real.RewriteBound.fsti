module Z3.Arith.Real.RewriteBound

open Z3.Ast.Syntax
open Z3.Ast.Tags
module A = Z3.Arith.Linear.Syntax
module D = Z3.Ast.Scope
module PW = Z3.Arith.RewritePolynomial
module R = Z3.Proof.Clause
module RL = Z3.Arith.Real.Semantics
module S = Z3.Datatype.Signature
module SG = Z3.Arith.RewriteSign
module T = Z3.Semantics.Core
module V = Z3.Datatype.Value

let difference (a b:expr) : expr =
  App { decl_name = "-"; domain = [get_sort a; get_sort a]; range = get_sort a;
        interp = Some op_arith_sub; int_params = [] } [a; b]

let sign (a b:expr) : bool & bool =
  match PW.normalize 64 (difference a b) with
  | Some p -> (SG.nonnegative p, SG.positive p)
  | None -> (false, false)

let verdict (r:A.relation) (a b:expr) : option bool =
  let above, strictly_above = sign a b in
  let below, strictly_below = sign b a in
  match r with
  | A.Le -> if below then Some true else if strictly_above then Some false else None
  | A.Lt -> if strictly_below then Some true else if above then Some false else None
  | A.Ge -> if above then Some true else if strictly_below then Some false else None
  | A.Gt -> if strictly_above then Some true else if below then Some false else None
  | A.Eq -> if strictly_above || strictly_below then Some false else None

let check (a b:expr) : bool =
  Some? (expression_budget 256 a) && Some? (expression_budget 256 b) &&
  (match A.comparison a with
   | Some (r, x, y) ->
     (match verdict r x y with
      | Some result -> b = (if result then R.true_expr else R.false_expr)
      | None -> false)
   | None -> false)

val lemma_check (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                (reals:RL.carrier base) (scope:list sort)
                (rho:V.environment base (S.signature s) scope) (a b:expr)
  : Lemma (requires RL.real_laws s bc model other reals /\ D.scoped scope a /\ D.scoped scope b /\
                    check a b)
          (ensures T.evaluate_at s bc model other scope rho a == T.evaluate_at s bc model other scope rho b)
