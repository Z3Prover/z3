module Z3.Bool.Soundness

open Z3.Ast.Syntax
open FStar.List.Tot
module V = Z3.Datatype.Value
module S = Z3.Datatype.Signature
module T = Z3.Semantics.Core
module X = Z3.Bool.Rewrite
module R = Z3.Proof.Clause
module B = Z3.Bool.TruthTable
module N = Z3.Bool.NormalForm
module D = Z3.Ast.Scope
module L = FStar.List.Tot
module CS = Z3.Proof.ClausalSemantics

val lemma_domain (args:list expr)
  : Lemma (T.boolean_sorts (R.boolean_domain args))

val lemma_classification (f:func_decl) (args:list expr)
  : Lemma (
      match X.native_bool_op f args with
      | B.BTrue -> T.classify f == T.Constant true
      | B.BFalse -> T.classify f == T.Constant false
      | B.BNot -> T.classify f == T.Negation
      | B.BImplies -> T.classify f == T.Implication
      | B.BNary op -> T.classify f == T.Nary op
      | B.BEq -> T.classify f == T.Equality bool_sort
      | B.BIte -> T.classify f == T.Choice bool_sort
      | B.Opaque -> True)

val lemma_not_at (#base:sort -> Type0) (s:S.checked_schema)
                 (bc:S.boolean_carrier base) (core:T.scalar_model base)
                 (other:V.interpretation base (S.signature s))
                 (scope:list sort) (rho:V.environment base (S.signature s) scope)
                 (a:expr)
  : Lemma (requires D.scoped scope a /\ get_sort a == bool_sort)
          (ensures D.scoped scope (R.mk_not_expr a) /\ get_sort (R.mk_not_expr a) == bool_sort /\
                   T.truth_at s bc core other scope rho (R.mk_not_expr a) ==
                   not (T.truth_at s bc core other scope rho a))

val lemma_or_at (#base:sort -> Type0) (s:S.checked_schema)
                (bc:S.boolean_carrier base) (core:T.scalar_model base)
                (other:V.interpretation base (S.signature s))
                (scope:list sort) (rho:V.environment base (S.signature s) scope)
                (a b:expr)
  : Lemma (requires D.scoped scope a /\ D.scoped scope b /\
                    get_sort a == bool_sort /\ get_sort b == bool_sort)
          (ensures T.truth_at s bc core other scope rho (App (R.or_decl [a; b]) [a; b]) ==
                   (T.truth_at s bc core other scope rho a ||
                    T.truth_at s bc core other scope rho b))

val lemma_cut (#base:sort -> Type0) (s:S.checked_schema)
                  (bc:S.boolean_carrier base) (model:T.scalar_model base)
                  (other:V.interpretation base (S.signature s))
                  (scope:list sort) (rho:V.environment base (S.signature s) scope)
                  (boundaries:list expr) (depth:nat) (e:expr)
  : Lemma (requires D.scoped scope e /\ get_sort e == bool_sort)
          (ensures B.geval (T.truth_at s bc model other scope rho)
                     (X.boolean_cut boundaries depth e) ==
                   T.truth_at s bc model other scope rho e)


val lemma_cut_args (#base:sort -> Type0) (s:S.checked_schema)
                   (bc:S.boolean_carrier base) (model:T.scalar_model base)
                   (other:V.interpretation base (S.signature s))
                   (scope:list sort) (rho:V.environment base (S.signature s) scope)
                   (boundaries:list expr) (depth:nat) (args:list expr)
                   (ss:list sort) (op:B.nary_op)
  : Lemma (requires D.scoped_args scope args /\ sorts_match args ss /\ T.boolean_sorts ss)
          (ensures B.geval_args (T.truth_at s bc model other scope rho) op
                     (X.boolean_cut_args boundaries depth args) ==
                   B.geval_args (T.truth_at s bc model other scope rho) op (L.map B.Atom args))


val lemma_equivalent (#base:sort -> Type0) (s:S.checked_schema)
                     (bc:S.boolean_carrier base) (model:T.scalar_model base)
                     (other:V.interpretation base (S.signature s))
                     (scope:list sort) (rho:V.environment base (S.signature s) scope)
                     (depth width:nat) (a b:expr)
  : Lemma (requires D.scoped scope a /\ D.scoped scope b /\ X.boolean_equiv depth width a b)
          (ensures T.truth_at s bc model other scope rho a ==
                   T.truth_at s bc model other scope rho b)

val lemma_search (#base:sort -> Type0) (s:S.checked_schema)
                 (bc:S.boolean_carrier base) (model:T.scalar_model base)
                 (other:V.interpretation base (S.signature s))
                 (scope:list sort) (rho:V.environment base (S.signature s) scope)
                 (a b:expr)
  : Lemma (requires D.scoped scope a /\ D.scoped scope b /\ X.boolean_search a b)
          (ensures T.truth_at s bc model other scope rho a ==
                   T.truth_at s bc model other scope rho b)

let connective_holds (op:X.connective) (v:CS.valuation) (args:list expr) : GTot bool =
  if op = X.Conjunction then CS.conj_holds v args else CS.clause_holds v args

val lemma_connective_evaluation (op:X.connective) (v:CS.valuation) (args:list expr)
  : Lemma (B.geval_args v (if op = X.Conjunction then B.And else B.Or) (L.map B.Atom args) ==
           connective_holds op v args)

val lemma_connective_append (op:X.connective) (v:CS.valuation) (xs ys:list expr)
  : Lemma (connective_holds op v (xs @ ys) ==
           (if op = X.Conjunction then connective_holds op v xs && connective_holds op v ys
            else connective_holds op v xs || connective_holds op v ys))


val lemma_boolean_scope_append (scope:list sort) (xs ys:list expr)
  : Lemma (requires D.scoped_args scope xs /\ D.scoped_args scope ys /\
                    X.boolean_args xs /\ X.boolean_args ys)
          (ensures D.scoped_args scope (xs @ ys) /\ X.boolean_args (xs @ ys))


val lemma_boolean_arguments_match (args:list expr)
  : Lemma (requires X.boolean_args args)
          (ensures sorts_match args (R.boolean_domain args))

val lemma_connective_at (#base:sort -> Type0) (s:S.checked_schema)
                        (bc:S.boolean_carrier base) (core:T.scalar_model base)
                        (other:V.interpretation base (S.signature s))
                        (scope:list sort) (rho:V.environment base (S.signature s) scope)
                        (op:X.connective) (args:list expr)
  : Lemma (requires D.scoped_args scope args /\ X.boolean_args args)
          (ensures T.truth_at s bc core other scope rho (App (X.connective_decl op args) args) ==
                   connective_holds op (T.truth_at s bc core other scope rho) args)

val lemma_flatten_expr (#base:sort -> Type0) (s:S.checked_schema)
                          (bc:S.boolean_carrier base) (core:T.scalar_model base)
                          (other:V.interpretation base (S.signature s))
                          (scope:list sort) (rho:V.environment base (S.signature s) scope)
                          (op:X.connective) (e:expr)
  : Lemma (requires D.scoped scope e /\ get_sort e == bool_sort)
          (ensures D.scoped_args scope (X.flatten_expr op e) /\
                   X.boolean_args (X.flatten_expr op e) /\
                   connective_holds op (T.truth_at s bc core other scope rho) (X.flatten_expr op e) ==
                   T.truth_at s bc core other scope rho e)


val lemma_flatten_args (#base:sort -> Type0) (s:S.checked_schema)
                       (bc:S.boolean_carrier base) (core:T.scalar_model base)
                       (other:V.interpretation base (S.signature s))
                       (scope:list sort) (rho:V.environment base (S.signature s) scope)
                       (op:X.connective) (args:list expr)
  : Lemma (requires D.scoped_args scope args /\ X.boolean_args args)
          (ensures D.scoped_args scope (X.flatten_args op args) /\
                   X.boolean_args (X.flatten_args op args) /\
                   connective_holds op (T.truth_at s bc core other scope rho) (X.flatten_args op args) ==
                   connective_holds op (T.truth_at s bc core other scope rho) args)


val lemma_flatten_rewrite (#base:sort -> Type0) (s:S.checked_schema)
                         (bc:S.boolean_carrier base) (core:T.scalar_model base)
                         (other:V.interpretation base (S.signature s))
                         (scope:list sort) (rho:V.environment base (S.signature s) scope)
                         (a b:expr)
  : Lemma (requires D.scoped scope a /\ D.scoped scope b /\ X.flatten_rewrite a == Some b)
          (ensures T.evaluate_at s bc core other scope rho a ==
                   T.evaluate_at s bc core other scope rho b)
