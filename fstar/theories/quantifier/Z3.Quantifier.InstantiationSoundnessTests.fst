module Z3.Quantifier.InstantiationSoundnessTests

open Z3.Ast.Syntax
module V = Z3.Datatype.Value
module S = Z3.Datatype.Signature
module T = Z3.Semantics.Core
module Q = Z3.Quantifier.Semantics
module K = Z3.Quantifier.InstantiationSoundness
module D = Z3.Ast.Scope
module C = Z3.Ast.Operators
module R = Z3.Proof.Clause
module Syntax = Z3.Quantifier.Instantiation

let body =
  Quantifier Forall_k [bool_sort] bool_sort (R.mk_eq_expr (Var 1 bool_sort) (Var 0 bool_sort))
let instantiated =
  Quantifier Forall_k [bool_sort] bool_sort (R.mk_eq_expr R.true_expr (Var 0 bool_sort))
let quantified = Quantifier Forall_k [bool_sort] bool_sort body
let formula = App (C.or_decl 2) [App C.not_decl [quantified]; instantiated]
let malformed = App (C.or_decl 0) [App C.not_decl [quantified]; instantiated]

let nested_instance (#base:sort -> Type0) (s:S.checked_schema)
                    (bc:S.boolean_carrier base) (eq:T.scalar_model base)
                    (other:V.interpretation base (S.signature s))
  : Lemma (requires Q.forall_elimination_model s bc other)
          (ensures D.scoped [] formula /\ Syntax.check [R.true_expr] formula /\
                   T.truth s bc eq other formula) =
  assert_norm (D.scoped [] formula /\ Syntax.check [R.true_expr] formula);
  K.lemma_check s bc eq other [R.true_expr] formula

let malformed_preserves_legacy_acceptance ()
  : Lemma (Syntax.check [R.true_expr] malformed /\ not (D.scoped [] malformed)) =
  assert_norm (Syntax.check [R.true_expr] malformed /\ not (D.scoped [] malformed))
