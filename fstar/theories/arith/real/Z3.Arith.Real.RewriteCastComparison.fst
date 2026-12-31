module Z3.Arith.Real.RewriteCastComparison

#set-options "--z3rlimit 10 --fuel 2 --ifuel 1"

open Z3.Ast.Syntax
open FStar.Real
module A = Z3.Arith.Linear.Syntax
module AR = Z3.Arith.Soundness
module D = Z3.Ast.Scope
module E = Z3.Arith.Polynomial
module LIN = Z3.Arith.Real.Linear
module PW = Z3.Arith.RewritePolynomial
module RC = Z3.Arith.Real.RewriteCast
module RL = Z3.Arith.Real.Semantics
module RZ = Z3.Arith.Real.RewriteZero
module S = Z3.Datatype.Signature
module T = Z3.Semantics.Core
module V = Z3.Datatype.Value

let lemma_operands (a:expr) (r:A.relation) (x y:expr)
  : Lemma (requires operands a == Some (r, x, y))
          (ensures A.comparison a == Some (r, RC.to_real x, RC.to_real y) /\
                   get_sort x == A.int_s /\ get_sort y == A.int_s) =
  match A.comparison a with
  | Some (_, App _ [_], App _ [_]) -> ()
  | _ -> ()

let lemma_comparison_difference (r:A.relation) (x y:real)
  : Lemma (E.numeric_relation r x y <==> E.numeric_relation r (x -. y) 0.0R) =
  match r with
  | A.Le | A.Lt | A.Ge | A.Gt | A.Eq -> ()

let lemma_operand_scope (scope:list sort) (x:expr)
  : Lemma (requires D.scoped scope x /\ get_sort x == A.int_s)
          (ensures D.scoped scope (RC.to_real x) /\ get_sort (RC.to_real x) == A.real_s /\
                   D.scoped scope (roundtrip x) /\ get_sort (roundtrip x) == A.int_s) =
  assert_norm (sort_eq A.int_s A.int_s);
  assert_norm (sort_eq A.real_s A.real_s);
  assert (D.scoped_args scope [x]);
  assert (sorts_match [x] RL.to_real_decl.domain);
  assert (D.scoped scope (RC.to_real x));
  assert (D.scoped_args scope [RC.to_real x]);
  assert (sorts_match [RC.to_real x] RL.to_int_decl.domain)

let lemma_difference (scope:list sort) (v:expr -> real) (x y:expr)
  : Lemma (requires PW.faithful scope v /\ D.scoped scope x /\ D.scoped scope y /\
                    get_sort x == A.int_s /\ get_sort y == A.int_s)
          (ensures D.scoped scope (difference x y) /\ get_sort (difference x y) == A.int_s /\
                   v (difference x y) == v (roundtrip x) -. v (roundtrip y)) =
  lemma_operand_scope scope x;
  lemma_operand_scope scope y;
  assert_norm (D.scoped scope negative_one);
  assert_norm (A.numeral negative_one == Some (-1, 1));
  assert (PW.primitive negative_one v);
  RZ.lemma_binary scope v "*" Z3.Ast.Tags.op_arith_mul negative_one (roundtrip y);
  RZ.lemma_binary scope v "+" Z3.Ast.Tags.op_arith_add
    (roundtrip x) (RZ.product negative_one (roundtrip y))

let lemma_roundtrip_numeric (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                            (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                            (reals:RL.carrier base) (scope:list sort)
                            (rho:V.environment base (S.signature s) scope) (x:expr)
  : Lemma (requires RL.real_laws s bc model other reals /\ D.scoped scope x /\
                    get_sort x == A.int_s /\ RC.check scope (roundtrip x) x)
          (ensures RL.numeric_at s bc model other reals scope rho (roundtrip x) ==
                     RL.numeric_at s bc model other reals scope rho x /\
                   RL.numeric_at s bc model other reals scope rho (RC.to_real x) ==
                     RL.numeric_at s bc model other reals scope rho x) =
  lemma_operand_scope scope x;
  RC.lemma_check s bc model other reals scope rho (roundtrip x) x;
  AR.lemma_integer_equality s bc model other scope rho (roundtrip x) x;
  RL.lemma_numeric_int_agreement s bc model other reals scope rho (roundtrip x);
  RL.lemma_numeric_int_agreement s bc model other reals scope rho x;
  RL.lemma_classify_canonical ();
  RL.lemma_to_real_coherent s bc model other reals scope rho RL.to_real_decl x

let lemma_check (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                (reals:RL.carrier base) (scope:list sort)
                (rho:V.environment base (S.signature s) scope) (a b:expr)
  : Lemma (requires RL.real_laws s bc model other reals /\ D.scoped scope a /\ D.scoped scope b /\
                    check scope a b)
          (ensures T.evaluate_at s bc model other scope rho a == T.evaluate_at s bc model other scope rho b) =
  let v = RL.numeric_valuation s bc model other reals scope rho in
  let primitive (term:expr)
    : Lemma (D.scoped scope term /\ A.numeric_sort (get_sort term) ==> PW.primitive term v) =
    if D.scoped scope term && A.numeric_sort (get_sort term) then
      LIN.lemma_polynomial_primitive s bc model other reals scope rho term in
  FStar.Classical.forall_intro primitive;
  match operands a, A.comparison b with
  | Some (r, x, y), Some (_, e, c) ->
    lemma_operands a r x y;
    LIN.lemma_comparison s bc model other reals scope rho a (RC.to_real x) (RC.to_real y) r;
    LIN.lemma_comparison s bc model other reals scope rho b e c r;
    assert (D.scoped_args scope [x]);
    assert (D.scoped_args scope [y]);
    assert (D.scoped scope x /\ D.scoped scope y);
    lemma_difference scope v x y;
    lemma_roundtrip_numeric s bc model other reals scope rho x;
    lemma_roundtrip_numeric s bc model other reals scope rho y;
    PW.lemma_check scope v e (difference x y);
    LIN.lemma_polynomial_primitive s bc model other reals scope rho c;
    assert (PW.primitive c v);
    lemma_comparison_difference r (v x) (v y);
    T.lemma_boolean_equality_at s bc model other scope rho a b;
    T.lemma_equality_at s bc model other scope rho a b
  | _, _ -> ()
