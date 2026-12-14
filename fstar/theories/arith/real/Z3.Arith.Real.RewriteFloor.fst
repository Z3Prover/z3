module Z3.Arith.Real.RewriteFloor

#set-options "--z3rlimit 10 --fuel 1 --ifuel 0"

open FStar.Real
module M = FStar.Math.Lemmas
module ID = FStar.IndefiniteDescription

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

let rec lemma_bounded (x:real) (lo hi:int)
  : Lemma (requires of_int lo <=. x /\ x <. of_int hi)
          (ensures exists (n:int). floor_interval x n)
          (decreases hi - lo) =
  if ID.strong_excluded_middle (x <. of_int (lo + 1)) then
    assert (floor_interval x lo)
  else
    lemma_bounded x (lo + 1) hi

let lemma_exists (x:real) : Lemma (exists (n:int). floor_interval x n) =
  archimedean x;
  archimedean (0.0R -. x);
  let hi = ID.indefinite_description_ghost nat (fun n -> x <. of_int n) in
  let bound = ID.indefinite_description_ghost nat (fun n -> 0.0R -. x <. of_int n) in
  lemma_bounded x (-bound) hi

let floor (x:real) : GTot (n:int{floor_interval x n}) =
  lemma_exists x;
  ID.indefinite_description_ghost int (fun n -> floor_interval x n)

let lemma_integral_iff (x:real) (n:int)
  : Lemma (requires floor_interval x n)
          (ensures ((exists (m:int). x == of_int m) <==> x == of_int n)) =
  if ID.strong_excluded_middle (exists (m:int). x == of_int m) then (
    let m = ID.indefinite_description_ghost int (fun m -> x == of_int m) in
    lemma_integer_cast x n m)

let lemma_rational_integral (n:int) (d:pos)
  : Lemma ((exists (m:int). of_int n /. of_int d == of_int m) <==> n % d == 0) =
  lemma_quotient n d;
  lemma_integral_iff (of_int n /. of_int d) (n / d);
  M.lemma_div_mod n d;
  assert (of_int n == of_int d *. of_int (n / d) +. of_int (n % d));
  assert ((of_int n /. of_int d) *. of_int d == of_int n)
