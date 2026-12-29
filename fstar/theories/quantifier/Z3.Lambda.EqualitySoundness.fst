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

let lemma_extensional (#base:sort -> Type0) (s:S.checked_schema)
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
             T.truth_at s bc eq other scope rho e == T.truth_at s bc eq other scope rho result) =
  let sigma = S.signature s in
  let i = T.interpretation s bc eq other in
  match e with
  | App _ [a; b] ->
    (match Syntax.lambda_view a, Syntax.lambda_view b with
     | Some (bound, left), Some (bound', right) ->
       K.lemma_lambda_view sigma supports i scope rho a bound left;
       K.lemma_lambda_view sigma supports i scope rho b bound' right;
       T.lemma_equality_at s bc eq other scope rho a b;
       Q.lemma_forall_truth s bc eq other scope rho bound (C.mk_eq_expr left right);
       let lb = V.typed_body sigma bound (get_sort left)
         (V.evaluate_body sigma i scope rho bound left) in
       let rb = V.typed_body sigma bound (get_sort right)
         (V.evaluate_body sigma i scope rho bound right) in
       let pointwise (vs:V.arguments base sigma (L.rev bound))
         : Lemma (
             T.truth_at s bc eq other (L.rev bound @ scope)
               (V.extend sigma scope (L.rev bound) vs rho) (C.mk_eq_expr left right) <==>
             lb vs == rb vs) =
         T.lemma_equality_at s bc eq other (L.rev bound @ scope)
           (V.extend sigma scope (L.rev bound) vs rho) left right in
       FStar.Classical.forall_intro pointwise;
       assert (extensional_case sigma i bound (get_sort left) lb rb);
       assert (i.quantification Lambda_k bound (get_sort left) lb ==
               i.quantification Lambda_k bound (get_sort right) rb <==>
               (forall (vs:V.arguments base sigma (L.rev bound)). lb vs == rb vs))
     | _, _ -> ())
  | _ -> ()
