module Z3.Arith.RewriteSign

#set-options "--z3rlimit 10 --fuel 2 --ifuel 1"

open FStar.Real
open Z3.Ast.Syntax
module P = Z3.Arith.RewritePolynomial

let lemma_square (x:real) : Lemma (0.0R <=. x *. x) =
  if 0.0R <=. x then () else ()

let lemma_product_nonnegative (x y:real)
  : Lemma (requires 0.0R <=. x /\ 0.0R <=. y)
          (ensures 0.0R <=. x *. y) = ()

let lemma_product_zero (x y:real)
  : Lemma (x *. y == 0.0R <==> (x == 0.0R \/ y == 0.0R)) = ()

let lemma_square_zero (x:real)
  : Lemma (x *. x == 0.0R <==> x == 0.0R) =
  lemma_product_zero x x

let lemma_sum_zero (x y:real)
  : Lemma (requires 0.0R <=. x /\ 0.0R <=. y)
          (ensures 0.0R <=. x +. y /\
                   (x +. y == 0.0R <==> (x == 0.0R /\ y == 0.0R))) = ()

let lemma_positive_sum (x y:real)
  : Lemma (requires 0.0R <. x /\ 0.0R <=. y)
          (ensures 0.0R <. x +. y) = ()

let lemma_consecutive (n:int) : Lemma (0 <= n * (n + 1)) =
  if n >= 0 then () else assert (n <= -1)

let lemma_product_sign (x y:real)
  : Lemma (x *. y <=. 0.0R <==>
           (x == 0.0R \/ y == 0.0R \/ ~((0.0R <=. x) == (0.0R <=. y)))) =
  lemma_product_zero x y;
  if 0.0R <=. x then
    (if 0.0R <=. y then () else ())
  else if 0.0R <=. y then () else ()

let rec lemma_monomial (xs:list expr) (rho:expr -> real)
  : Lemma (requires paired xs) (ensures 0.0R <=. P.monomial xs rho)
          (decreases xs) =
  match xs with
  | [] -> ()
  | x :: y :: rest ->
    lemma_monomial rest rho;
    lemma_square (rho x);
    lemma_product_nonnegative (rho x *. rho x) (P.monomial rest rho);
    assert_norm (P.monomial (x :: y :: rest) rho ==
                 rho x *. (rho y *. P.monomial rest rho))
  | _ -> ()

let lemma_term (n:int) (xs:list expr) (rho:expr -> real)
  : Lemma (requires n = 0 \/ (n > 0 /\ paired xs))
          (ensures 0.0R <=. of_int n *. P.monomial xs rho) =
  if n <> 0 then (
    lemma_monomial xs rho;
    lemma_product_nonnegative (of_int n) (P.monomial xs rho))

let rec lemma_nonnegative (p:P.polynomial) (rho:expr -> real)
  : Lemma (requires nonnegative p) (ensures 0.0R <=. P.value p rho)
          (decreases p) =
  match p with
  | [] -> ()
  | (n, xs) :: rest ->
    lemma_term n xs rho;
    lemma_nonnegative rest rho

let rec lemma_positive (p:P.polynomial) (rho:expr -> real)
  : Lemma (requires positive p) (ensures 0.0R <. P.value p rho)
          (decreases p) =
  match p with
  | [] -> ()
  | (n, xs) :: rest ->
    lemma_term n xs rho;
    lemma_nonnegative rest rho;
    if n > 0 && xs = [] then
      lemma_positive_sum (of_int n) (P.value rest rho)
    else (
      lemma_positive rest rho;
      lemma_positive_sum (P.value rest rho) (of_int n *. P.monomial xs rho))
