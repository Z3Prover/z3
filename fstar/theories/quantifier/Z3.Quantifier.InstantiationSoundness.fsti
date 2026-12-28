module Z3.Quantifier.InstantiationSoundness

open Z3.Ast.Syntax
open FStar.List.Tot
module V = Z3.Datatype.Value
module S = Z3.Datatype.Signature
module T = Z3.Semantics.Core
module Q = Z3.Quantifier.Semantics
module B = Z3.Semantics.Binding
module D = Z3.Ast.Scope
module C = Z3.Ast.Operators
module R = Z3.Proof.Clause
module Syntax = Z3.Quantifier.Instantiation
module L = FStar.List.Tot
module LP = FStar.List.Tot.Properties

val lemma_reverse_sorts (args acc:list expr) (ss sacc:list sort)
  : Lemma (requires sorts_match args ss /\ sorts_match acc sacc)
          (ensures sorts_match (L.rev_acc args acc) (L.rev_acc ss sacc))


val lemma_check (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                (args:list expr) (formula:expr)
  : Lemma (requires Q.forall_elimination_model s bc other /\
                    D.scoped [] formula /\ Syntax.check args formula)
          (ensures T.truth s bc eq other formula)
