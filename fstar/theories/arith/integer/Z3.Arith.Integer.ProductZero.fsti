module Z3.Arith.Integer.ProductZero

open Z3.Ast.Syntax
module A = Z3.Arith.Linear.Syntax
module AR = Z3.Arith.Soundness
module D = Z3.Ast.Scope
module I = Z3.Arith.Integer.Semantics
module L = FStar.List.Tot
module S = Z3.Datatype.Signature
module T = Z3.Semantics.Core
module V = Z3.Datatype.Value

val lemma_product_zero (#base:sort -> Type0) (s:S.checked_schema)
  (bc:S.boolean_carrier base) (model:T.scalar_model base)
  (other:V.interpretation base (S.signature s))
  (scope:list sort) (rho:V.environment base (S.signature s) scope)
  (f:func_decl) (args:list expr) (factor:expr)
  : Lemma (requires D.scoped scope (App f args) /\
                    I.classify f == I.Calculate A.Mul /\ L.mem factor args /\
                    AR.integer s bc model other scope rho factor == 0)
          (ensures AR.integer s bc model other scope rho (App f args) == 0)
