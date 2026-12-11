module Z3.Definition.Instance

open Z3.Ast.Syntax
module S = Z3.Datatype.Signature
module V = Z3.Datatype.Value
module T = Z3.Semantics.Core
module Q = Z3.Quantifier.Semantics
module Scope = Z3.Ast.Scope
module Sub = Z3.Ast.Substitution
module Model = Z3.Definition.Model

val lemma_instance (#base:sort -> Type0) (s:S.checked_schema)
  (bc:S.boolean_carrier base) (eq:T.scalar_model base)
  (other:V.interpretation base (S.signature s))
  (inputs:list expr) (formula:expr) (t:sort) (d:Model.definition s inputs formula)
  (scope:list sort) (rho:V.environment base (S.signature s) scope) (arg result:expr)
  : Lemma (requires d.Z3.Definition.Syntax.symbol.domain == [t] /\
      Q.forall_model s bc other /\ T.truth s bc eq other formula /\
      Scope.scoped scope arg /\ get_sort arg == t /\
      Sub.substitute [arg] d.Z3.Definition.Syntax.body == Some result)
    (ensures Scope.scoped scope result /\ get_sort result == bool_sort /\
      T.evaluate_at s bc eq other scope rho (App d.Z3.Definition.Syntax.symbol [arg]) ==
      T.evaluate_at s bc eq other scope rho result)
