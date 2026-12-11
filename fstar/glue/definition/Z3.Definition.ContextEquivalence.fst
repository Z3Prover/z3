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

let rec lemma_matches (#base:sort -> Type0) (s:S.checked_schema)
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
    (decreases items) =
  match items with
  | [] -> ()
  | item :: rest ->
    (match item.Context.definition.D.symbol.domain with
     | [t] ->
       if Eq.equivalent fuel item.Context.definition a b then
         Eq.lemma_equivalent s bc eq other inputs item.Context.formula t
           item.Context.definition scope rho fuel a b
       else lemma_matches s bc eq other inputs rest scope rho fuel a b
     | _ -> lemma_matches s bc eq other inputs rest scope rho fuel a b)
