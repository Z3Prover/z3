module Z3.Arith.Real.RewriteProductSign

#set-options "--z3rlimit 10 --fuel 2 --ifuel 1"

open Z3.Ast.Syntax
open FStar.Real
module A = Z3.Arith.Linear.Syntax
module BS = Z3.Bool.Soundness
module D = Z3.Ast.Scope
module L = FStar.List.Tot
module LIN = Z3.Arith.Real.Linear
module PW = Z3.Arith.RewritePolynomial
module R = Z3.Proof.Clause
module RL = Z3.Arith.Real.Semantics
module RZ = Z3.Arith.Real.RewriteZero
module S = Z3.Datatype.Signature
module SG = Z3.Arith.RewriteSign
module T = Z3.Semantics.Core
module V = Z3.Datatype.Value

let lemma_nonnegative_shape (x c:expr)
  : Lemma (requires A.numeric_sort (get_sort x) /\ get_sort x == get_sort c)
          (ensures A.comparison (nonnegative x c) == Some (A.Ge, x, c)) =
  assert (L.map get_sort ([] <: list expr) == []);
  assert (L.map get_sort [c] == [get_sort c]);
  assert (L.map get_sort [x; c] == [get_sort x; get_sort c]);
  match nonnegative x c with
  | App f args ->
    assert (args == [x; c]);
    assert (A.application f args bool_sort ">=" Z3.Ast.Tags.op_arith_ge)
  | _ -> ()

#push-options "--fuel 0 --ifuel 0 --smtencoding.nl_arith_repr native"
let lemma_product_nonnegative (x y:real)
  : Lemma (0.0R <=. x *. y <==>
           (x == 0.0R \/ y == 0.0R \/
            ((0.0R <=. x) == (0.0R <=. y)))) =
  if 0.0R <=. x then (if 0.0R <=. y then () else ())
  else (if 0.0R <=. y then () else ())
#pop-options

let lemma_endpoints (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                    (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                    (reals:RL.carrier base) (scope:list sort)
                    (rho:V.environment base (S.signature s) scope) (negative:bool) (c e x y:expr)
  : Lemma (requires RL.real_laws s bc model other reals /\ D.scoped scope e /\
                    sign_endpoints negative c e == Some (x, y) /\ A.numeral c == Some (0, 1) /\
                    get_sort x == get_sort c /\ get_sort y == get_sort c)
          (ensures D.scoped scope x /\ D.scoped scope y /\ get_sort e == bool_sort /\
                   A.numeric_sort (get_sort x) /\
                   (T.truth_at s bc model other scope rho e <==>
                    (RL.numeric_at s bc model other reals scope rho x == 0.0R \/
                     RL.numeric_at s bc model other reals scope rho y == 0.0R \/
                     (if negative then
                        ~((0.0R <=. RL.numeric_at s bc model other reals scope rho x) ==
                          (0.0R <=. RL.numeric_at s bc model other reals scope rho y))
                      else
                        ((0.0R <=. RL.numeric_at s bc model other reals scope rho x) ==
                         (0.0R <=. RL.numeric_at s bc model other reals scope rho y)))))) =
  match e with
  | App f [n; zeros] ->
    assert (D.scoped_args scope [n; zeros]);
    assert (D.scoped_args scope [zeros]);
    assert (D.scoped scope zeros);
    RZ.lemma_endpoints s bc model other reals scope rho zeros false x y;
    let gx = nonnegative x c in
    let gy = nonnegative y c in
    let eq = R.mk_eq_expr gx gy in
    assert (D.scoped scope n);
    assert (n == (if negative then R.mk_not_expr eq else eq));
    if negative then (
      assert (D.scoped_args scope [eq]);
      assert (D.scoped scope eq));
    assert (D.scoped_args scope [gx; gy]);
    assert (D.scoped_args scope [gy]);
    assert (D.scoped scope gx /\ D.scoped scope gy);
    lemma_nonnegative_shape x c;
    lemma_nonnegative_shape y c;
    LIN.lemma_comparison s bc model other reals scope rho gx x c A.Ge;
    LIN.lemma_comparison s bc model other reals scope rho gy y c A.Ge;
    LIN.lemma_polynomial_primitive s bc model other reals scope rho c;
    assert (PW.primitive c (RL.numeric_valuation s bc model other reals scope rho));
    T.lemma_boolean_equality_at s bc model other scope rho gx gy;
    if negative then BS.lemma_not_at s bc model other scope rho eq;
    BS.lemma_or_at s bc model other scope rho n zeros
  | _ -> ()

let lemma_check (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                (reals:RL.carrier base) (scope:list sort)
                (rho:V.environment base (S.signature s) scope) (a b:expr)
  : Lemma (requires RL.real_laws s bc model other reals /\ D.scoped scope a /\ D.scoped scope b /\
                    check a b)
          (ensures T.evaluate_at s bc model other scope rho a == T.evaluate_at s bc model other scope rho b) =
  let v = RL.numeric_valuation s bc model other reals scope rho in
  let primitive (term:expr)
    : Lemma (D.scoped scope term /\ A.numeric_sort (get_sort term) ==> PW.primitive term v) =
    if D.scoped scope term && A.numeric_sort (get_sort term) then
      LIN.lemma_polynomial_primitive s bc model other reals scope rho term in
  FStar.Classical.forall_intro primitive;
  match A.comparison a with
  | Some (rel, e, c) ->
    LIN.lemma_comparison s bc model other reals scope rho a e c rel;
    (match sign_endpoints (rel = A.Le) c b with
     | Some (x, y) ->
       lemma_endpoints s bc model other reals scope rho (rel = A.Le) c b x y;
       RZ.lemma_binary scope v "*" Z3.Ast.Tags.op_arith_mul x y;
       PW.lemma_check scope v e (RZ.product x y);
       LIN.lemma_polynomial_primitive s bc model other reals scope rho c;
       assert (PW.primitive c v);
       if rel = A.Le then SG.lemma_product_sign (v x) (v y)
       else lemma_product_nonnegative (v x) (v y);
       T.lemma_boolean_equality_at s bc model other scope rho a b;
       T.lemma_equality_at s bc model other scope rho a b
     | _ -> ())
  | _ -> ()
