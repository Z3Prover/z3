module Z3.Arith.Integer.ScopedComparison

#set-options "--fuel 2 --ifuel 1 --z3rlimit 20"

open Z3.Ast.Syntax
module A = Z3.Arith.Linear.Syntax
module AR = Z3.Arith.Soundness
module D = Z3.Ast.Scope
module S = Z3.Datatype.Signature
module T = Z3.Semantics.Core
module V = Z3.Datatype.Value

let lemma_lowering (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                   (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                   (scope:list sort) (rho:V.environment base (S.signature s) scope) (a b:expr)
  : Lemma (requires D.scoped scope a /\ D.scoped scope b /\ lowering a b)
          (ensures get_sort a == bool_sort /\ get_sort b == bool_sort /\
                   (T.truth_at s bc model other scope rho a <==>
                    T.truth_at s bc model other scope rho b)) =
  match A.comparison a, A.comparison b with
  | Some (A.Gt, x, y), Some (A.Ge, difference, one) ->
    AR.lemma_int_comparison s bc model other scope rho a A.Gt x y;
    AR.lemma_int_comparison s bc model other scope rho b A.Ge difference one;
    AR.lemma_difference s bc model other scope rho difference x y;
    AR.lemma_int_numeral s bc model other scope rho 1 one
  | _, _ -> ()

let lemma_check (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                (scope:list sort) (rho:V.environment base (S.signature s) scope) (a b:expr)
  : Lemma (requires check scope a b)
          (ensures T.evaluate_at s bc model other scope rho a ==
                   T.evaluate_at s bc model other scope rho b) =
  if lowering a b then lemma_lowering s bc model other scope rho a b
  else lemma_lowering s bc model other scope rho b a;
  T.lemma_boolean s bc (T.evaluate_at s bc model other scope rho a);
  T.lemma_boolean s bc (T.evaluate_at s bc model other scope rho b)
