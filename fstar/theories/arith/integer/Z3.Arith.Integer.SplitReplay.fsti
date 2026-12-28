module Z3.Arith.Integer.SplitReplay

open Z3.Ast.Syntax
module G = Z3.Arith.Linear.GomorySyntax
module S = Z3.Datatype.Signature
module T = Z3.Semantics.Core
module V = Z3.Datatype.Value

val check (c:G.certificate) (conclusion:expr) (facts:list expr) : bool

val lemma_check (#base:sort -> Type0) (s:S.checked_schema)
  (bc:S.boolean_carrier base) (model:T.scalar_model base)
  (other:V.interpretation base (S.signature s))
  (c:G.certificate) (conclusion:expr) (facts:list expr)
  : Lemma (requires check c conclusion facts /\ T.truths s bc model other facts)
          (ensures T.truth s bc model other conclusion)
