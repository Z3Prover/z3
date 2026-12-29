module Z3.Arith.Integer.Split

open Z3.Ast.Syntax
module D = Z3.Ast.Scope
module G = Z3.Arith.Linear.GomorySyntax
module S = Z3.Datatype.Signature
module T = Z3.Semantics.Core
module V = Z3.Datatype.Value
module A = Z3.Arith.Linear.Syntax

val lemma_split (#base:sort -> Type0) (s:S.checked_schema)
  (bc:S.boolean_carrier base) (model:T.scalar_model base)
  (other:V.interpretation base (S.signature s))
  (scope:list sort) (rho:V.environment base (S.signature s) scope)
  (c:G.certificate)
  : Lemma (requires D.scoped scope c.split /\ get_sort c.split == A.int_s)
          (ensures T.truth_at s bc model other scope rho (G.branch false c) \/
                   T.truth_at s bc model other scope rho (G.branch true c))
