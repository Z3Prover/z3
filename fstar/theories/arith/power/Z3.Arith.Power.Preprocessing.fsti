module Z3.Arith.Power.Preprocessing

open FStar.Real
module N = Z3.Arith.Rewriter.Power
module P = FStar.Math.Pow

#set-options "--fuel 1 --ifuel 0 --z3rlimit 20"

(* Value-level audit of arith_rewriter::mk_power_core and reduce_power.
   Positive real powers use the library's constructive power, not Exp's
   admitted axioms. Integer-power identities also cover negative bases.
   Zero to a nonzero exponent is Z3's zero-totalization; 0^0 stays opaque. *)

let zero_base_value (zero_zero y:real) : real =
  if y == zero then zero_zero else zero

let zero_exponent_value (zero_zero x:real) : real =
  if x == zero then zero_zero else one

let nonnegative_power (zero_zero:real) (x:real{x >=. zero}) (y:real) : real =
  if x == zero then zero_base_value zero_zero y else P.pow x y

val rewrite_zero_nonzero_exponent (zero_zero y:real)
  : Lemma (requires y =!= zero)
          (ensures zero_base_value zero_zero y == zero)

val preserve_zero_zero (zero_zero:real)
  : Lemma (zero_base_value zero_zero zero == zero_zero /\
           zero_exponent_value zero_zero zero == zero_zero)

val integer_positive (x:real) (n:nat)
  : Lemma (requires x >. zero) (ensures N.ipow x n >. zero)


val integer_nonzero (x:real) (n:nat)
  : Lemma (requires x =!= zero) (ensures N.ipow x n =!= zero)


val integer_nonnegative (x:real) (n:nat)
  : Lemma (requires x >=. zero) (ensures N.ipow x n >=. zero)


[@@"opaque_to_smt"]
let nonzero_power (x:real{x =!= zero}) (n:nat)
  : r:real{r =!= zero /\ r == N.ipow x n} =
  integer_nonzero x n;
  N.ipow x n

val integer_base_mono (x z:real) (n:nat)
  : Lemma (requires zero <=. x /\ x <=. z)
          (ensures N.ipow x n <=. N.ipow z n)


val integer_bridge (x:P.rpos) (n:nat)
  : Lemma (P.pow x (of_int n) == N.ipow x n)


val rewrite_base_one (y:real) : Lemma (P.pow one y == one)

val rewrite_exponent_one (x:P.rpos) : Lemma (P.pow x one == x)

val rewrite_exponent_zero (x:P.rpos) : Lemma (P.pow x zero == one)

val rewrite_zero_natural (n:pos) : Lemma (N.ipow zero n == zero)

val rewrite_natural_expansion (x:P.rpos) (n:nat)
  : Lemma (P.pow x (of_int n) == N.ipow x n)

val reciprocal_integer (x:real{x =!= zero}) (n:nat)
  : Lemma (N.ipow (one /. x) n *. N.ipow x n == one)


val rewrite_negative_integer (x:P.rpos) (n:pos)
  : Lemma (P.pow x (zero -. of_int n) == N.ipow (one /. x) n)

val rewrite_negative_real (x:P.rpos) (y:real)
  : Lemma (P.pow x (zero -. y) == P.pow (one /. x) y)

val rewrite_nested_positive (x:P.rpos) (y z:real)
  : Lemma (P.pow (P.pow x y) z == P.pow x (y *. z))

val rewrite_nested_natural (x:real) (m n:nat)
  : Lemma (N.ipow (N.ipow x m) n == N.ipow x (m * n))

val rewrite_nested_negative_integer (x:real{x =!= zero}) (m n:pos)
  : Lemma (one /. nonzero_power (nonzero_power x m) n ==
           one /. nonzero_power x (m * n))

val rewrite_fractional_split (x:P.rpos) (m:nat) (d:pos)
  : Lemma (P.pow x (of_int m /. of_int d) ==
           P.pow (P.pow x (one /. of_int d)) (of_int m))

val rational_root_equation (x:P.rpos) (m:nat) (d:pos)
  : Lemma (N.ipow (P.pow x (of_int m /. of_int d)) d == N.ipow x m)

val rational_root_unique (x:P.rpos) (m:nat) (d:pos) (r:P.rpos)
  : Lemma (requires N.ipow r d == N.ipow x m)
          (ensures P.pow x (of_int m /. of_int d) == r)

val nonnegative_root_axiom (zero_zero:real) (x:real{x >=. zero}) (m d:pos)
  : Lemma (N.ipow (nonnegative_power zero_zero x (of_int m /. of_int d)) d ==
           N.ipow x m)

val reduce_zero_equality (c x:real) (n:pos)
  : Lemma ((c *. N.ipow x n == zero) <==> (c *. x == zero))

val reduce_zero_order (c x:real) (n:pos)
  : Lemma ((c *. N.ipow x n >=. zero) <==>
           (c *. N.ipow x (if n % 2 = 0 then 2 else 1) >=. zero))


#push-options "--fuel 3"
val fold_half_square ()
  : Lemma (P.pow 0.5R 2.0R == 0.25R)

val fold_quarter_root ()
  : Lemma (P.pow 0.25R 0.5R == 0.5R)

#pop-options
