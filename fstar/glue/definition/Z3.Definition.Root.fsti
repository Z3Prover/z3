module Z3.Definition.Root

open Z3.Ast.Syntax
module S = Z3.Datatype.Signature
module V = Z3.Datatype.Value
module T = Z3.Semantics.Core
module TR = Z3.Semantics.Model
module Context = Z3.Definition.Context

val lemma_build_root (u:TR.uninterpreted) (s:S.checked_schema)
  (bc:S.boolean_carrier (TR.carrier u)) (eq:T.scalar_model (TR.carrier u))
  (inputs:list expr) (items:list (Context.item s inputs)) (other:TR.interp u s)
  : Lemma (requires TR.root_model u s other)
    (ensures TR.root_model u s (Context.build s bc eq inputs items other))
