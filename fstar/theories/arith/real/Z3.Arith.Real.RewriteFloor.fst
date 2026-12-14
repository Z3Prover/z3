module Z3.Arith.Real.RewriteFloor

#set-options "--z3rlimit 10 --fuel 1 --ifuel 0"

open FStar.Real
module M = FStar.Math.Lemmas

let lemma_integer (n:int) : Lemma (floor_interval (of_int n) n) = ()

let lemma_unique (x:real) (n m:int)
  : Lemma (requires floor_interval x n /\ floor_interval x m)
          (ensures n == m) =
  if n < m then assert (of_int (n + 1) <=. of_int m)
  else if m < n then assert (of_int (m + 1) <=. of_int n)

let lemma_integer_cast (x:real) (n m:int)
  : Lemma (requires floor_interval x n /\ x == of_int m)
          (ensures n == m) =
  lemma_integer m;
  lemma_unique x n m

let lemma_translation (x:real) (n k:int)
  : Lemma (requires floor_interval x n)
          (ensures floor_interval (x +. of_int k) (n + k)) = ()

let lemma_rational (n:int) (d:pos) (k:int)
  : Lemma (requires d * k <= n /\ n < d * (k + 1))
          (ensures floor_interval (of_int n /. of_int d) k) =
  assert ((of_int n /. of_int d) *. of_int d == of_int n);
  assert (of_int (d * k) == of_int d *. of_int k);
  assert (of_int (d * (k + 1)) == of_int d *. of_int (k + 1))

let lemma_quotient (n:int) (d:pos)
  : Lemma (floor_interval (of_int n /. of_int d) (n / d)) =
  M.lemma_div_mod n d;
  M.lemma_mod_lt n d;
  lemma_rational n d (n / d)
