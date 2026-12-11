module Z3.Proof.CommutativitySoundness

open Z3.Ast.Syntax
module C = Z3.Proof.Commutativity
module D = Z3.Ast.Scope
module V = Z3.Datatype.Value
module S = Z3.Datatype.Signature
module T = Z3.Semantics.Core
module I = Z3.Arith.Integer.Semantics
module A = Z3.Arith.Soundness

val lemma_step (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
               (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
               (scope:list sort) (rho:V.environment base (S.signature s) scope)
               (a b:expr)
  : Lemma (requires D.scoped scope a /\ D.scoped scope b /\ C.commutativity_step a b)
          (ensures T.evaluate_at s bc model other scope rho a ==
                   T.evaluate_at s bc model other scope rho b)
