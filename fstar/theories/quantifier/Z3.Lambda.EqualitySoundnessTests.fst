module Z3.Lambda.EqualitySoundnessTests

open Z3.Ast.Syntax
module V = Z3.Datatype.Value
module S = Z3.Datatype.Signature
module T = Z3.Semantics.Core
module Q = Z3.Quantifier.Semantics
module D = Z3.Ast.Scope
module K = Z3.Semantics.Lambda
module E = Z3.Lambda.EqualitySoundness
module Syntax = Z3.Lambda.Syntax
module C = Z3.Proof.Clause
module Tests = Z3.Semantics.LambdaTests

let input = C.mk_eq_expr Tests.constant Tests.expanded
let result =
  Quantifier Forall_k Tests.bound bool_sort (C.mk_eq_expr Tests.body Tests.body)

let constant_and_lambda_views (#base:sort -> Type0) (s:S.checked_schema)
                              (bc:S.boolean_carrier base) (eq:T.scalar_model base)
                              (other:V.interpretation base (S.signature s))
                              (supports:list sort -> sort -> bool)
                              (rho:V.environment base (S.signature s) [Tests.outer])
  : Lemma (requires Q.forall_model s bc other /\
                    K.constant_model (S.signature s) supports (T.interpretation s bc eq other) /\
                    E.extensional_model (S.signature s) supports (T.interpretation s bc eq other) /\
                    supports Tests.bound Tests.outer)
          (ensures D.scoped [Tests.outer] input /\ D.scoped [Tests.outer] result /\
                   T.truth_at s bc eq other [Tests.outer] rho input ==
                   T.truth_at s bc eq other [Tests.outer] rho result) =
  assert_norm (D.scoped [Tests.outer] input /\ Syntax.extensional input == Some result);
  E.lemma_extensional s bc eq other supports [Tests.outer] rho input result
