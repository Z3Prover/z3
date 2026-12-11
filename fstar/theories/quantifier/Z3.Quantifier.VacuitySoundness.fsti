module Z3.Quantifier.VacuitySoundness

open Z3.Ast.Syntax
open FStar.List.Tot
module L = FStar.List.Tot
module LP = FStar.List.Tot.Properties
module V = Z3.Datatype.Value
module S = Z3.Datatype.Signature
module T = Z3.Semantics.Core
module Q = Z3.Quantifier.Semantics
module E = Z3.Quantifier.SkolemSoundness
module D = Z3.Ast.Scope
module X = Z3.Quantifier.Vacuity
module P = Z3.Quantifier.VacuityScope

let inhabitant_of (#base:sort -> Type0) (s:S.checked_schema)
                  (other:V.interpretation base (S.signature s)) (t:sort)
  : GTot (V.value base (S.signature s) t) =
  other.V.application
    { decl_name = "inhabitant"; domain = []; range = t; interp = None; int_params = [] } []

val lemma_exists_truth (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                       (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                       (scope:list sort) (rho:V.environment base (S.signature s) scope)
                       (bound:list sort) (body:expr)
  : Lemma (requires E.exists_model s bc other /\
                    D.scoped (L.rev bound @ scope) body /\ get_sort body == bool_sort)
          (ensures
            T.truth_at s bc eq other scope rho (Quantifier Exists_k bound bool_sort body) <==>
            (exists (vs:V.arguments base (S.signature s) (L.rev bound)).
               T.truth_at s bc eq other (L.rev bound @ scope)
                 (V.extend (S.signature s) scope (L.rev bound) vs rho) body))

val lemma_remove_at (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                    (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                    (scope:list sort) (rho:V.environment base (S.signature s) scope)
                    (n:nat) (q e:expr)
  : Lemma (requires Q.forall_model s bc other /\ E.exists_model s bc other /\
                    D.scoped scope q /\ X.remove n q == Some e)
          (ensures D.scoped scope e /\
                   V.evaluate (S.signature s) (T.interpretation s bc eq other) scope rho q ==
                   V.evaluate (S.signature s) (T.interpretation s bc eq other) scope rho e)

val lemma_first_removal_at (#base:sort -> Type0) (s:S.checked_schema)
                               (bc:S.boolean_carrier base) (eq:T.scalar_model base)
                               (other:V.interpretation base (S.signature s))
                               (scope:list sort) (rho:V.environment base (S.signature s) scope)
                               (remaining n:nat) (q e:expr)
  : Lemma (requires Q.forall_model s bc other /\ E.exists_model s bc other /\
                    D.scoped scope q /\ X.first_removal remaining n q == Some e)
          (ensures D.scoped scope e /\
                   V.evaluate (S.signature s) (T.interpretation s bc eq other) scope rho q ==
                   V.evaluate (S.signature s) (T.interpretation s bc eq other) scope rho e)


val lemma_step_at (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                  (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                  (scope:list sort) (rho:V.environment base (S.signature s) scope)
                  (q e:expr)
  : Lemma (requires Q.forall_model s bc other /\ E.exists_model s bc other /\
                    D.scoped scope q /\ X.step q == Some e)
          (ensures D.scoped scope e /\
                   V.evaluate (S.signature s) (T.interpretation s bc eq other) scope rho q ==
                   V.evaluate (S.signature s) (T.interpretation s bc eq other) scope rho e)

val lemma_equivalent_sort (fuel:nat) (scope:list sort) (a b:expr)
  : Lemma (requires D.scoped scope a /\ D.scoped scope b /\ X.equivalent fuel a b)
          (ensures get_sort a == get_sort b)


val lemma_equivalent_at (#base:sort -> Type0) (s:S.checked_schema)
                            (bc:S.boolean_carrier base) (eq:T.scalar_model base)
                            (other:V.interpretation base (S.signature s))
                            (fuel:nat) (scope:list sort)
                            (rho:V.environment base (S.signature s) scope) (a b:expr)
  : Lemma (requires Q.forall_model s bc other /\ E.exists_model s bc other /\
                    D.scoped scope a /\ D.scoped scope b /\ X.equivalent fuel a b)
          (ensures V.evaluate (S.signature s) (T.interpretation s bc eq other) scope rho a ==
                   V.evaluate (S.signature s) (T.interpretation s bc eq other) scope rho b)


val lemma_equivalent_args_at (#base:sort -> Type0) (s:S.checked_schema)
                             (bc:S.boolean_carrier base) (eq:T.scalar_model base)
                             (other:V.interpretation base (S.signature s))
                             (fuel:nat) (scope:list sort)
                             (rho:V.environment base (S.signature s) scope)
                             (xs ys:list expr) (ss:list sort)
  : Lemma (requires Q.forall_model s bc other /\ E.exists_model s bc other /\
                    D.scoped_args scope xs /\ D.scoped_args scope ys /\
                    sorts_match xs ss /\ sorts_match ys ss /\ X.equivalent_args fuel xs ys)
          (ensures V.evaluate_args (S.signature s) (T.interpretation s bc eq other) scope rho xs ss ==
                   V.evaluate_args (S.signature s) (T.interpretation s bc eq other) scope rho ys ss)
