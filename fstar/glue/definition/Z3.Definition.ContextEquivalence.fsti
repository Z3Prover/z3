module Z3.Definition.ContextEquivalence

open Z3.Ast.Syntax
module S = Z3.Datatype.Signature
module D = Z3.Definition.Syntax
module V = Z3.Datatype.Value
module T = Z3.Semantics.Core
module Q = Z3.Quantifier.Semantics
module Scope = Z3.Ast.Scope
module Context = Z3.Definition.Context
module Eq = Z3.Definition.Equivalence

let rec matches (s:S.checked_schema) (inputs:list expr) (items:list (Context.item s inputs))
  (fuel:nat) (a b:expr) : Tot bool (decreases items) =
  match items with
  | [] -> false
  | item :: rest ->
    (match item.Context.definition.D.symbol.domain with
     | [_] -> Eq.equivalent fuel item.Context.definition a b || matches s inputs rest fuel a b
     | _ -> matches s inputs rest fuel a b)

val lemma_matches (#base:sort -> Type0) (s:S.checked_schema)
  (bc:S.boolean_carrier base) (eq:T.scalar_model base)
  (other:V.interpretation base (S.signature s))
  (inputs:list expr) (items:list (Context.item s inputs))
  (scope:list sort) (rho:V.environment base (S.signature s) scope)
  (fuel:nat) (a b:expr)
  : Lemma (requires Q.forall_model s bc other /\
      T.truths s bc eq other (Context.formulas s inputs items) /\
      Scope.scoped scope a /\ Scope.scoped scope b /\ matches s inputs items fuel a b)
    (ensures get_sort a == get_sort b /\
      T.evaluate_at s bc eq other scope rho a == T.evaluate_at s bc eq other scope rho b)
