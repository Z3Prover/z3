module Z3.Arith.RewriteIntegral

#set-options "--z3rlimit 10 --fuel 2 --ifuel 1"

open Z3.Ast.Syntax
open FStar.Real
module A = Z3.Arith.Linear.Syntax
module P = Z3.Arith.RewritePolynomial
module S = Z3.Arith.Linear.Semantics

let rec lemma_integer_product (xs:list expr) (rho:expr -> real) (iv:expr -> GTot int)
  : Lemma (requires integer_factors xs /\ agrees rho iv)
          (ensures P.monomial xs rho == of_int (integer_product xs iv))
          (decreases xs) =
  match xs with
  | [] -> ()
  | x :: rest ->
    assert (rho x == of_int (iv x));
    lemma_integer_product rest rho iv;
    S.lemma_of_int_product (iv x) (integer_product rest iv)

let rec lemma_integral_value (p:P.polynomial) (rho:expr -> real) (iv:expr -> GTot int)
  : Lemma (requires integral p /\ agrees rho iv)
          (ensures P.value p rho == of_int (integer_value p iv))
          (decreases p) =
  match p with
  | [] -> ()
  | (n, xs) :: rest ->
    lemma_integer_product xs rho iv;
    lemma_integral_value rest rho iv;
    S.lemma_of_int_product n (integer_product xs iv)
