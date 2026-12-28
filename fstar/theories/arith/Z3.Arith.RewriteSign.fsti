module Z3.Arith.RewriteSign

#set-options "--z3rlimit 10 --fuel 2 --ifuel 1"

open FStar.Real
open Z3.Ast.Syntax
module P = Z3.Arith.RewritePolynomial

let rec paired (xs:list expr) : Tot bool (decreases xs) =
  match xs with
  | [] -> true
  | x :: y :: rest -> x = y && paired rest
  | _ -> false

let rec nonnegative (p:P.polynomial) : Tot bool (decreases p) =
  match p with
  | [] -> true
  | (n, xs) :: rest -> (n = 0 || (n > 0 && paired xs)) && nonnegative rest

let rec positive_constant (p:P.polynomial) : Tot bool (decreases p) =
  match p with
  | [] -> false
  | (n, xs) :: rest -> (n > 0 && xs = []) || positive_constant rest

let positive (p:P.polynomial) : bool = nonnegative p && positive_constant p

val lemma_square (x:real) : Lemma (0.0R <=. x *. x)

val lemma_product_nonnegative (x y:real)
  : Lemma (requires 0.0R <=. x /\ 0.0R <=. y)
          (ensures 0.0R <=. x *. y)

val lemma_product_zero (x y:real)
  : Lemma (x *. y == 0.0R <==> (x == 0.0R \/ y == 0.0R))

val lemma_square_zero (x:real)
  : Lemma (x *. x == 0.0R <==> x == 0.0R)

val lemma_sum_zero (x y:real)
  : Lemma (requires 0.0R <=. x /\ 0.0R <=. y)
          (ensures 0.0R <=. x +. y /\
                   (x +. y == 0.0R <==> (x == 0.0R /\ y == 0.0R)))

val lemma_positive_sum (x y:real)
  : Lemma (requires 0.0R <. x /\ 0.0R <=. y)
          (ensures 0.0R <. x +. y)

val lemma_consecutive (n:int) : Lemma (0 <= n * (n + 1))

val lemma_product_sign (x y:real)
  : Lemma (x *. y <=. 0.0R <==>
           (x == 0.0R \/ y == 0.0R \/ ~((0.0R <=. x) == (0.0R <=. y))))

val lemma_monomial (xs:list expr) (rho:expr -> real)
  : Lemma (requires paired xs) (ensures 0.0R <=. P.monomial xs rho)

val lemma_nonnegative (p:P.polynomial) (rho:expr -> real)
  : Lemma (requires nonnegative p) (ensures 0.0R <=. P.value p rho)

val lemma_positive (p:P.polynomial) (rho:expr -> real)
  : Lemma (requires positive p) (ensures 0.0R <. P.value p rho)
