module Z3.Arith.RewriteIntegral

#set-options "--z3rlimit 10 --fuel 2 --ifuel 1"

open Z3.Ast.Syntax
open FStar.Real
module A = Z3.Arith.Linear.Syntax
module P = Z3.Arith.RewritePolynomial

let rec integer_factors (xs:list expr) : Tot bool (decreases xs) =
  match xs with [] -> true | x :: rest -> get_sort x = A.int_s && integer_factors rest

let rec integral (p:P.polynomial) : Tot bool (decreases p) =
  match p with [] -> true | (_, xs) :: rest -> integer_factors xs && integral rest

let rec integer_product (xs:list expr) (iv:expr -> GTot int)
  : GTot int (decreases xs) =
  match xs with [] -> 1 | x :: rest -> iv x * integer_product rest iv

let rec integer_value (p:P.polynomial) (iv:expr -> GTot int)
  : GTot int (decreases p) =
  match p with [] -> 0 | (n, xs) :: rest -> n * integer_product xs iv + integer_value rest iv

let agrees (rho:expr -> real) (iv:expr -> GTot int) : prop =
  forall (e:expr). get_sort e == A.int_s ==> rho e == of_int (iv e)

val lemma_integral_value (p:P.polynomial) (rho:expr -> real) (iv:expr -> GTot int)
  : Lemma (requires integral p /\ agrees rho iv)
          (ensures P.value p rho == of_int (integer_value p iv))
