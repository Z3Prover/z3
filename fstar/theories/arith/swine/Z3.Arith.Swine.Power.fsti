module Z3.Arith.Swine.Power

(* Checked by the parent WSL F* session with stock Z3 4.13.3.
   See ZWINE_NFV_REPORT.md for commands and audit boundaries.
   Integer power is not the reciprocal-based real power operation. *)

#set-options "--fuel 2 --ifuel 0 --z3rlimit 10"

let magnitude (y:int) : nat = if y < 0 then -y else y

let rec power (x:int) (n:nat) : Tot int (decreases n) =
  if n = 0 then 1 else x * power x (n - 1)

let exp (x y:int) : int = power x (magnitude y)

val power_succ (x:int) (n:nat)
  : Lemma (power x (n+1) == x*power x n)

val power_zero (x:int) : Lemma (power x 0 == 1)

val magnitude_neg (y:int) : Lemma (magnitude (-y) == magnitude y)

val magnitude_product (y z:int)
  : Lemma (magnitude (y*z) == magnitude y * magnitude z)

val magnitude_parity (y:int)
  : Lemma (magnitude y % 2 == y % 2)

val mul_assoc (a b c:int)
  : Lemma ((a*b)*c == a*(b*c))

val mul_four (a b c d:int)
  : Lemma ((a*b)*(c*d) == (a*c)*(b*d))

val power_add (x:int) (m n:nat)
  : Lemma (ensures power x (m+n) == power x m * power x n)


val power_product (x z:int) (n:nat)
  : Lemma (ensures power (x*z) n == power x n * power z n)


val power_merge (x:int) (m n:nat)
  : Lemma (ensures power (power x m) n == power x (m*n))


val power_one_base (n:nat)
  : Lemma (ensures power 1 n == 1)

val power_nonzero (x:int) (n:nat)
  : Lemma (requires x <> 0) (ensures power x n <> 0)


val power_zero_base (n:pos) : Lemma (power 0 n == 0)

val power_positive (x:pos) (n:nat)
  : Lemma (ensures power x n >= 1)

val power_nonnegative (x:nat) (n:nat)
  : Lemma (ensures power x n >= 0)

val power_sign (x:int) (n:nat)
  : Lemma (ensures power (-x) n ==
            (if n % 2 = 0 then power x n else -power x n))


val base_monotone (x z:nat) (n:nat)
  : Lemma (requires x <= z) (ensures power x n <= power z n)


val base_strict (x z:pos) (n:pos)
  : Lemma (requires x < z) (ensures power x n < power z n)


val exponent_monotone (x:pos) (m n:nat)
  : Lemma (requires m <= n) (ensures power x m <= power x n)


val exponent_strict (x:int{x > 1}) (m n:nat)
  : Lemma (requires m < n) (ensures power x m < power x n)


val growth (x:int{x > 1}) (n:int{n > 1})
  : Lemma (requires x+n > 4)
          (ensures power x n > x*n+1)


val rewrite_zero (x:int) : Lemma (exp x 0 == 1)

val rewrite_one (x:int) : Lemma (exp x 1 == x)

val rewrite_one_base (y:int) : Lemma (exp 1 y == 1)

val rewrite_neg_exponent (x y:int) : Lemma (exp x (-y) == exp x y)

val rewrite_minus_one_base (y:int)
  : Lemma (exp (-1) y == (if y%2 = 0 then 1 else -1))

val rewrite_zero_base (y:int)
  : Lemma (exp 0 y == (if y = 0 then 1 else 0))

val rewrite_nonnegative_numeral (x:int) (n:nat)
  : Lemma (exp x n == power x n)

val rewrite_nested (x y z:int)
  : Lemma (exp (exp x y) z == exp x (y*z))

val rewrite_common_exponent (x z y:int)
  : Lemma (exp x y * exp z y == exp (x*z) y)

val halve (x:int) (n:nat)
  : Lemma (power x n ==
      (if n % 2 = 0 then 1 else x) * power (x*x) (n/2))

let rec square_budget (budget:nat) (x:int) (n:nat)
  : Tot (r:option int{
      match r with | None -> True | Some v -> v == power x n})
      (decreases budget) =
  if n = 0 then Some 1
  else if budget = 0 then None
  else
    let tail = square_budget (budget-1) (x*x) (n/2) in
    halve x n;
    match tail with
    | None -> None
    | Some v -> Some (if n%2 = 0 then v else x*v)

val checked_acceptance (x y candidate:int) (budget:nat)
  : Lemma (requires square_budget budget x (magnitude y) == Some candidate)
          (ensures candidate == exp x y)
