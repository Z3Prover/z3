module Z3.Proof.DistinctSoundness

open Z3.Ast.Syntax
module V = Z3.Datatype.Value
module S = Z3.Datatype.Signature
module T = Z3.Semantics.Core
module D = Z3.Ast.Scope
module A = Z3.Proof.Distinct

val distinct_from_at (#base:sort -> Type0) (s:S.checked_schema)
  (bc:S.boolean_carrier base) (core:T.scalar_model base)
  (other:V.interpretation base (S.signature s))
  (scope:list sort) (rho:V.environment base (S.signature s) scope)
  (a:expr{D.scoped scope a}) (args:list expr{D.scoped_args scope args}) : GTot bool

val distinct_values_at (#base:sort -> Type0) (s:S.checked_schema)
  (bc:S.boolean_carrier base) (core:T.scalar_model base)
  (other:V.interpretation base (S.signature s))
  (scope:list sort) (rho:V.environment base (S.signature s) scope)
  (args:list expr{D.scoped_args scope args}) : GTot bool

val lemma_from_nil (#base:sort -> Type0) (s:S.checked_schema)
  (bc:S.boolean_carrier base) (core:T.scalar_model base)
  (other:V.interpretation base (S.signature s))
  (scope:list sort) (rho:V.environment base (S.signature s) scope)
  (a:expr{D.scoped scope a})
  : Lemma (distinct_from_at s bc core other scope rho a [] == true)

val lemma_from_cons (#base:sort -> Type0) (s:S.checked_schema)
  (bc:S.boolean_carrier base) (core:T.scalar_model base)
  (other:V.interpretation base (S.signature s))
  (scope:list sort) (rho:V.environment base (S.signature s) scope)
  (a:expr{D.scoped scope a}) (b:expr{D.scoped scope b})
  (rest:list expr{D.scoped_args scope rest})
  : Lemma (distinct_from_at s bc core other scope rho a (b :: rest) ==
           (not (T.equal_tree core.reflection (T.evaluate_at s bc core other scope rho a)
                                               (T.evaluate_at s bc core other scope rho b)) &&
            distinct_from_at s bc core other scope rho a rest))

val lemma_values_nil (#base:sort -> Type0) (s:S.checked_schema)
  (bc:S.boolean_carrier base) (core:T.scalar_model base)
  (other:V.interpretation base (S.signature s))
  (scope:list sort) (rho:V.environment base (S.signature s) scope)
  : Lemma (distinct_values_at s bc core other scope rho [] == true)

val lemma_values_cons (#base:sort -> Type0) (s:S.checked_schema)
  (bc:S.boolean_carrier base) (core:T.scalar_model base)
  (other:V.interpretation base (S.signature s))
  (scope:list sort) (rho:V.environment base (S.signature s) scope)
  (a:expr{D.scoped scope a}) (rest:list expr{D.scoped_args scope rest})
  : Lemma (distinct_values_at s bc core other scope rho (a :: rest) ==
           (distinct_from_at s bc core other scope rho a rest &&
            distinct_values_at s bc core other scope rho rest))

unfold let model (#base:sort -> Type0) (s:S.checked_schema)
  (bc:S.boolean_carrier base) (core:T.scalar_model base)
  (other:V.interpretation base (S.signature s)) : prop =
  forall (scope:list sort) (rho:V.environment base (S.signature s) scope)
         (f:func_decl) (args:list expr).
    D.scoped scope (App f args) /\ A.distinct_app f args ==>
    (T.truth_at s bc core other scope rho (App f args) ==
     distinct_values_at s bc core other scope rho args)

val lemma_duplicate_rewrite (#base:sort -> Type0) (s:S.checked_schema)
  (bc:S.boolean_carrier base) (core:T.scalar_model base)
  (other:V.interpretation base (S.signature s))
  (scope:list sort) (rho:V.environment base (S.signature s) scope)
  (a b:expr)
  : Lemma (requires model s bc core other /\ D.scoped scope a /\
                    A.duplicate_rewrite a b)
          (ensures T.truth_at s bc core other scope rho a ==
                   T.truth_at s bc core other scope rho b)

(* The Sorted core interprets `distinct` at every arity as pairwise
   distinctness (Z3.Semantics.Core.distinct_values), so every Sorted
   interpretation is a distinct model. *)
val lemma_model (#base:sort -> Type0) (s:S.checked_schema)
  (bc:S.boolean_carrier base) (core:T.scalar_model base)
  (other:V.interpretation base (S.signature s))
  : Lemma (model s bc core other)
