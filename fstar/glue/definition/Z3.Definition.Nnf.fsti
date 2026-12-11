module Z3.Definition.Nnf

open Z3.Ast.Syntax
module S = Z3.Datatype.Signature
module D = Z3.Definition.Syntax
module V = Z3.Datatype.Value
module T = Z3.Semantics.Core
module Q = Z3.Quantifier.Semantics
module P = Z3.Document.Syntax
module U = Z3.Proof.Syntax
module NR = Z3.Quantifier.NnfReplay
module SP = Z3.Proof.Checker
module Scope = Z3.Ast.Scope
module Context = Z3.Definition.Context
module CE = Z3.Definition.ContextEquivalence

let rec bounded_items (s:S.checked_schema) (inputs:list expr)
  (items:list (Context.item s inputs)) (remaining:nat)
  : Tot bool (decreases items) =
  match items with
  | [] -> true
  | item :: rest ->
    if remaining = 0 then false
    else if None? (expression_budget 1024 item.Context.definition.D.body) then false
    else bounded_items s inputs rest (remaining - 1)

let candidate (s:S.checked_schema) (inputs:list expr) (items:list (Context.item s inputs))
  (entry:P.entry) : option U.judgment =
  if entry.P.premise_ids <> [] then None
  else if None? (expression_budget 1024 entry.P.formula) then None
  else if not (bounded_items s inputs items 16) then None
  else match entry.P.rule, U.classify_fact entry.P.formula with
  | U.QuantifierIntroduction c, Some (U.Equal a b)
  | U.QuantifierIntroduction c, Some (U.Observational a b) ->
    if NR.nnf_root c && Scope.scoped [] a && Scope.scoped [] b &&
       SP.boolean_expression s (SP.proposition (U.Equal a b)) &&
       CE.matches s inputs items 64 a b
    then U.classify_fact entry.P.formula else None
  | _, _ -> None

val lemma_candidate (#base:sort -> Type0) (s:S.checked_schema)
  (bc:S.boolean_carrier base) (eq:T.scalar_model base)
  (other:V.interpretation base (S.signature s))
  (inputs:list expr) (items:list (Context.item s inputs))
  (entry:P.entry) (j:U.judgment)
  : Lemma (requires Q.forall_model s bc other /\
      T.truths s bc eq other (Context.formulas s inputs items) /\
      candidate s inputs items entry == Some j)
    (ensures T.truth s bc eq other (SP.proposition j))
