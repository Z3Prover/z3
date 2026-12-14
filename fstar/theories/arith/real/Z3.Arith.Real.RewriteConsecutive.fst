module Z3.Arith.Real.RewriteConsecutive

#set-options "--z3rlimit 10 --fuel 2 --ifuel 1"

open Z3.Ast.Syntax
open FStar.Real
module A = Z3.Arith.Linear.Syntax
module AR = Z3.Arith.Soundness
module D = Z3.Ast.Scope
module E = Z3.Arith.Polynomial
module IG = Z3.Arith.RewriteIntegral
module L = FStar.List.Tot
module LIN = Z3.Arith.Real.Linear
module PW = Z3.Arith.RewritePolynomial
module R = Z3.Proof.Clause
module RL = Z3.Arith.Real.Semantics
module S = Z3.Datatype.Signature
module SG = Z3.Arith.RewriteSign
module T = Z3.Semantics.Core
module V = Z3.Datatype.Value

let lemma_offset (scope:list sort) (v:expr -> real) (n:int) (e x:expr)
  : Lemma (requires PW.faithful scope v /\ D.scoped scope e /\ offset n e == Some x)
          (ensures D.scoped scope x /\ get_sort x == A.int_s /\ v e == v x +. of_int n) =
  match e with
  | App f [a; one] ->
    assert (D.scoped_args scope [a; one]);
    assert (D.scoped_args scope [one]);
    assert (D.scoped scope one);
    assert (A.same_sort A.int_s [a; one]);
    assert (A.same_sort A.int_s [one]);
    assert (PW.primitive one v);
    assert (v one == of_int n);
    assert (PW.primitive e v);
    assert (L.map v ([] <: list expr) == []);
    assert (L.map v [one] == [v one]);
    assert (L.map v [a; one] == [v a; v one]);
    assert (E.numeric_sum [v one] == v one);
    assert (PW.calculate A.Add [v a; v one] == v a +. v one)
  | _ -> ()

let lemma_real_consecutive (n:int)
  : Lemma (0.0R <=. of_int n *. (of_int n +. 1.0R)) =
  SG.lemma_consecutive n;
  assert (of_int (n * (n + 1)) == of_int n *. (of_int n +. 1.0R))

let lemma_real_preceding (n:int)
  : Lemma (0.0R <=. of_int n *. (of_int n +. of_int (-1))) =
  SG.lemma_consecutive (n - 1);
  assert (n * (n - 1) == (n - 1) * ((n - 1) + 1));
  assert (of_int (n * (n - 1)) == of_int n *. (of_int n +. of_int (-1)))

let lemma_product (scope:list sort) (v:expr -> real) (iv:expr -> GTot int) (e:expr)
  : Lemma (requires PW.faithful scope v /\ IG.agrees v iv /\
                    D.scoped scope e /\ Some? (consecutive e))
          (ensures 0.0R <=. v e) =
  match e with
  | App f [x; y] ->
    assert (D.scoped_args scope [x; y]);
    assert (D.scoped_args scope [y]);
    assert (D.scoped scope x /\ D.scoped scope y);
    assert (A.same_sort A.int_s [x; y]);
    assert (A.same_sort A.int_s [y]);
    assert (PW.primitive e v);
    assert (L.map v ([] <: list expr) == []);
    assert (L.map v [y] == [v y]);
    assert (L.map v [x; y] == [v x; v y]);
    assert (E.numeric_product [v y] == v y);
    assert (PW.calculate A.Mul [v x; v y] == v x *. v y);
    if offset 1 x = Some y then (
      lemma_offset scope v 1 x y;
      lemma_real_consecutive (iv y))
    else if offset (-1) x = Some y then (
      lemma_offset scope v (-1) x y;
      lemma_real_preceding (iv y))
    else if offset 1 y = Some x then (
      lemma_offset scope v 1 y x;
      lemma_real_consecutive (iv x))
    else (
      lemma_offset scope v (-1) y x;
      lemma_real_preceding (iv x))
  | _ -> ()

let lemma_check (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                (reals:RL.carrier base) (scope:list sort)
                (rho:V.environment base (S.signature s) scope) (a b:expr)
  : Lemma (requires RL.real_laws s bc model other reals /\ D.scoped scope a /\ D.scoped scope b /\
                    check a b)
          (ensures T.evaluate_at s bc model other scope rho a == T.evaluate_at s bc model other scope rho b) =
  let v = RL.numeric_valuation s bc model other reals scope rho in
  let iv = AR.integer s bc model other scope rho in
  let primitive (term:expr)
    : Lemma (D.scoped scope term /\ A.numeric_sort (get_sort term) ==> PW.primitive term v) =
    if D.scoped scope term && A.numeric_sort (get_sort term) then
      LIN.lemma_polynomial_primitive s bc model other reals scope rho term in
  FStar.Classical.forall_intro primitive;
  let agrees (term:expr)
    : Lemma (get_sort term == A.int_s ==> v term == of_int (iv term)) = () in
  FStar.Classical.forall_intro agrees;
  match A.comparison a with
  | Some (A.Ge, e, zero) ->
    LIN.lemma_comparison s bc model other reals scope rho a e zero A.Ge;
    lemma_product scope v iv e;
    assert (PW.primitive zero v);
    (match b with
     | App f [] ->
       T.lemma_evaluate_core_at s bc model other scope rho f [];
       T.lemma_truth_boolean s bc true
     | _ -> ());
    T.lemma_boolean_equality_at s bc model other scope rho a b;
    T.lemma_equality_at s bc model other scope rho a b
  | _ -> ()
