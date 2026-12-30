module Z3.Quantifier.InstantiationTests

open Z3.Ast.Syntax
module Syntax = Z3.Quantifier.Instantiation
module C = Z3.Ast.Operators
module R = Z3.Proof.Clause
module D = Z3.Ast.Scope

let forall_boolean = Quantifier Forall_k [bool_sort] bool_sort (Var 0 bool_sort)
let valid = App (C.or_decl 2) [App C.not_decl [forall_boolean]; R.true_expr]
let malformed = App (C.or_decl 0) [App C.not_decl [forall_boolean]; R.true_expr]

let native_acceptance_and_scope_boundary ()
  : Lemma (Syntax.check [R.true_expr] valid /\
           Syntax.check [R.true_expr] malformed /\ not (D.scoped [] malformed) /\
           not (Syntax.check [] valid) /\
           not (Syntax.check [R.false_expr] valid) /\
           not (Syntax.check [Var 0 bool_sort] valid)) =
  assert_norm (Syntax.check [R.true_expr] valid /\
               Syntax.check [R.true_expr] malformed /\ not (D.scoped [] malformed) /\
               not (Syntax.check [] valid) /\
               not (Syntax.check [R.false_expr] valid) /\
               not (Syntax.check [Var 0 bool_sort] valid))
