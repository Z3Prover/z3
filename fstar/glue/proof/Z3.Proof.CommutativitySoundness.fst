module Z3.Proof.CommutativitySoundness

open Z3.Ast.Syntax
module C = Z3.Proof.Commutativity
module D = Z3.Ast.Scope
module V = Z3.Datatype.Value
module S = Z3.Datatype.Signature
module T = Z3.Semantics.Core
module I = Z3.Arith.Integer.Semantics
module A = Z3.Arith.Soundness

let lemma_step (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
               (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
               (scope:list sort) (rho:V.environment base (S.signature s) scope)
               (a b:expr)
  : Lemma (requires D.scoped scope a /\ D.scoped scope b /\ C.commutativity_step a b)
          (ensures T.evaluate_at s bc model other scope rho a ==
                   T.evaluate_at s bc model other scope rho b) =
  match a, b with
  | App f [x; y], App _ [_; _] ->
    assert (b == App f [y; x]);
    assert (f.domain == [get_sort x; get_sort y]);
    assert (get_sort x == get_sort y);
    V.lemma_sort_eq (get_sort x) (get_sort y);
    assert_norm (T.evaluate_arguments_at s bc model other scope rho
      [x; y] [get_sort x; get_sort y] ==
      [T.evaluate_at s bc model other scope rho x; T.evaluate_at s bc model other scope rho y]);
    assert_norm (T.evaluate_arguments_at s bc model other scope rho
      [y; x] [get_sort y; get_sort x] ==
      [T.evaluate_at s bc model other scope rho y; T.evaluate_at s bc model other scope rho x]);
    if C.arithmetic_decl f then (
      let op = if f.interp = Some Z3.Ast.Tags.op_plus
               then Z3.Arith.Linear.Syntax.Add else Z3.Arith.Linear.Syntax.Mul in
      assert (I.classify f == I.Calculate op);
      A.lemma_int_binary s bc model other scope rho f x y op;
      A.lemma_int_binary s bc model other scope rho f y x op;
      A.lemma_integer_equality s bc model other scope rho a b
    ) else (
      T.lemma_evaluate_core_at s bc model other scope rho f [x; y];
      T.lemma_evaluate_core_at s bc model other scope rho f [y; x];
      match T.classify f with
      | T.Equality _ ->
        T.lemma_equal_tree model.T.reflection
          (T.evaluate_at s bc model other scope rho x)
          (T.evaluate_at s bc model other scope rho y);
        T.lemma_equal_tree model.T.reflection
          (T.evaluate_at s bc model other scope rho y)
          (T.evaluate_at s bc model other scope rho x)
      | _ -> ()
    )
  | _, _ -> ()
