module Z3.Arith.Integer.ScopedComparison

open Z3.Ast.Syntax
module A = Z3.Arith.Linear.Syntax
module AR = Z3.Arith.Soundness
module D = Z3.Ast.Scope
module S = Z3.Datatype.Signature
module T = Z3.Semantics.Core
module V = Z3.Datatype.Value

let lowering (a b:expr) : bool =
  match A.comparison a, A.comparison b with
  | Some (A.Gt, x, y), Some (A.Ge, difference, one) ->
    get_sort x = A.int_s && get_sort y = A.int_s &&
    AR.difference difference = Some (x, y) && AR.int_numeral 1 one
  | _, _ -> false

let check (scope:list sort) (a b:expr) : bool =
  Some? (arguments_budget 256 [a; b]) &&
  D.scoped scope a && D.scoped scope b &&
  (lowering a b || lowering b a)

val lemma_lowering (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                   (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                   (scope:list sort) (rho:V.environment base (S.signature s) scope) (a b:expr)
  : Lemma (requires D.scoped scope a /\ D.scoped scope b /\ lowering a b)
          (ensures get_sort a == bool_sort /\ get_sort b == bool_sort /\
                   (T.truth_at s bc model other scope rho a <==>
                    T.truth_at s bc model other scope rho b))

val lemma_check (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                (scope:list sort) (rho:V.environment base (S.signature s) scope) (a b:expr)
  : Lemma (requires check scope a b)
          (ensures T.evaluate_at s bc model other scope rho a ==
                   T.evaluate_at s bc model other scope rho b)
