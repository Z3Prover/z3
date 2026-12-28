module Z3.Lambda.EqualitySoundness

open Z3.Ast.Syntax
open FStar.List.Tot
module V = Z3.Datatype.Value
module S = Z3.Datatype.Signature
module T = Z3.Semantics.Core
module Q = Z3.Quantifier.Semantics
module D = Z3.Ast.Scope
module K = Z3.Semantics.Lambda
module Syntax = Z3.Lambda.Syntax
module C = Z3.Proof.Clause
module L = FStar.List.Tot

let extensional_case (#base:sort -> Type0) (sigma:V.signature)
                     (i:V.interpretation base sigma) (bound:list sort) (element:sort)
                     (left right:V.arguments base sigma (L.rev bound) -> GTot (V.value base sigma element))
  : prop =
  i.quantification Lambda_k bound element left == i.quantification Lambda_k bound element right
  <==> (forall (vs:V.arguments base sigma (L.rev bound)). left vs == right vs)

let extensional_model (#base:sort -> Type0) (sigma:V.signature)
                      (supports:list sort -> sort -> bool)
                      (i:V.interpretation base sigma) : prop =
  forall (bound:list sort) (element:sort{supports bound element})
         (left right:V.arguments base sigma (L.rev bound) -> GTot (V.value base sigma element)).
    extensional_case sigma i bound element left right

let supported_extensional (supports:list sort -> sort -> bool) (e:expr) : bool =
  match e with
  | App _ [a; _] ->
    (match Syntax.lambda_view a with
     | Some (bound, body) -> supports bound (get_sort body)
     | None -> false)
  | _ -> false

let view_models (#base:sort -> Type0) (sigma:V.signature)
                (supports:list sort -> sort -> bool)
                (i:V.interpretation base sigma) (e:expr) : prop =
  match e with
  | App _ [a; b] -> K.view_model sigma supports i a /\ K.view_model sigma supports i b
  | _ -> True

val lemma_extensional (#base:sort -> Type0) (s:S.checked_schema)
                      (bc:S.boolean_carrier base) (eq:T.scalar_model base)
                      (other:V.interpretation base (S.signature s))
                      (supports:list sort -> sort -> bool)
                      (scope:list sort) (rho:V.environment base (S.signature s) scope)
                      (e result:expr)
  : Lemma (requires
      Q.forall_model s bc other /\
      extensional_model (S.signature s) supports (T.interpretation s bc eq other) /\
      view_models (S.signature s) supports (T.interpretation s bc eq other) e /\
      supported_extensional supports e /\
      D.scoped scope e /\ Syntax.extensional e == Some result)
    (ensures D.scoped scope result /\ get_sort result == bool_sort /\
             T.truth_at s bc eq other scope rho e == T.truth_at s bc eq other scope rho result)
