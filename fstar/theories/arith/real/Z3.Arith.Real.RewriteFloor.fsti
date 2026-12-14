module Z3.Arith.Real.RewriteFloor

#set-options "--z3rlimit 10 --fuel 1 --ifuel 0"

open FStar.Real

let floor_interval (x:real) (n:int) : prop =
  of_int n <=. x /\ x <. of_int (n + 1)

val lemma_integer (n:int) : Lemma (floor_interval (of_int n) n)

val lemma_unique (x:real) (n m:int)
  : Lemma (requires floor_interval x n /\ floor_interval x m)
          (ensures n == m)

val lemma_integer_cast (x:real) (n m:int)
  : Lemma (requires floor_interval x n /\ x == of_int m)
          (ensures n == m)

val lemma_translation (x:real) (n k:int)
  : Lemma (requires floor_interval x n)
          (ensures floor_interval (x +. of_int k) (n + k))

val lemma_rational (n:int) (d:pos) (k:int)
  : Lemma (requires d * k <= n /\ n < d * (k + 1))
          (ensures floor_interval (of_int n /. of_int d) k)

val lemma_quotient (n:int) (d:pos)
  : Lemma (floor_interval (of_int n /. of_int d) (n / d))

val lemma_exists (x:real) : Lemma (exists (n:int). floor_interval x n)

val floor (x:real) : GTot (n:int{floor_interval x n})

val lemma_integral_iff (x:real) (n:int)
  : Lemma (requires floor_interval x n)
          (ensures ((exists (m:int). x == of_int m) <==> x == of_int n))

val lemma_rational_integral (n:int) (d:pos)
  : Lemma ((exists (m:int). of_int n /. of_int d == of_int m) <==> n % d == 0)
