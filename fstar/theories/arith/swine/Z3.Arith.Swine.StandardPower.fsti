module Z3.Arith.Swine.StandardPower

module P = Z3.Arith.Swine.Power
module R = Z3.Arith.Swine.Refinements
module Prime = Z3.Arith.Swine.Prime
module I = Z3.Arith.Swine.Interpolation

#set-options "--fuel 2 --ifuel 0 --z3rlimit 10 --smtencoding.nl_arith_repr native"

(* The original modules retain their absolute-exponent model. This bridge
   reuses its natural-power kernel for the SMT-LIB integer operation. *)
let exp (x y:int) : int =
  if y < 0 && x <> 1 && x <> -1 then 0 else P.exp x y

val nonnegative (x:int) (y:nat)
  : Lemma (exp x y == P.power x y /\ exp x y == P.exp x y)

val negative (x:int) (y:int{y < 0})
  : Lemma (exp x y ==
      (if x = 1 then 1 else if x = -1 then (if y%2 = 0 then 1 else -1) else 0))

val zero_exponent (x:int) : Lemma (exp x 0 == 1)

val one_exponent (x:int) : Lemma (exp x 1 == x)

val one_base (y:int) : Lemma (exp 1 y == 1)

val minus_one_base (y:int)
  : Lemma (exp (-1) y == (if y%2 = 0 then 1 else -1))

val zero_base (y:int)
  : Lemma (exp 0 y == (if y = 0 then 1 else 0))

val base_sign (x y:int)
  : Lemma (exp (-x) y == (if y%2 = 0 then exp x y else -exp x y))

val nonunit_power (x:int{x <> 1 /\ x <> -1}) (n:pos)
  : Lemma (P.power x n <> 1 /\ P.power x n <> -1)

val nested (x y z:int)
  : Lemma (exp (exp x y) z ==
      exp x (if y < 0 && z < 0 then -(y*z) else y*z))

val common_base (x y z:int)
  : Lemma (exp x y * exp x z ==
      (if x <> 1 && x <> -1 && (y < 0 || z < 0) then 0 else exp x (y+z)))

val common_exponent (x z y:int)
  : Lemma (exp x y * exp z y == exp (x*z) y)

val bounding (x y:int)
  : Lemma (
      (y = 0 ==> exp x y == 1) /\
      (y = 1 ==> exp x y == x) /\
      (x = 1 ==> exp x y == 1) /\
      (y >= 0 ==> ((x = 0 /\ y <> 0) <==> exp x y = 0)) /\
      (x > 0 /\ y >= 0 ==> exp x y >= 1) /\
      (x > 1 /\ y > 1 /\ x+y > 4 ==> exp x y > x*y+1))

val monotonicity (x y z w:int)
  : Lemma ((x > 1 /\ y > 0 /\ z >= x /\ w >= y /\ (z > x \/ w > y)) ==>
      exp z w > exp x y)

val prime (d:int{FStar.Math.Euclid.is_prime d}) (x y:int)
  : Lemma (y >= 0 ==> ((exp x y % d = 0) <==> (x % d = 0 /\ y <> 0)))

val induction (x y z w:int) (delta:pos)
  : Lemma ((x = z /\ y >= 0 /\ w-y = delta) ==>
      exp z w == exp x y * P.power x delta)

val interpolation_upper (x y:int) (a b c d:pos)
  : Lemma (requires a <= b /\ c <= d)
      (ensures (a <= x /\ x <= b /\ c <= y /\ y <= d) ==>
        I.width a b * I.width c d * exp x y <= I.numerator x y a b c d)

val interpolation_lower (x y:int) (a c:pos)
  : Lemma ((x >= 1 /\ y >= c) ==>
      exp x y >= I.numerator x y a (a+1) c (c+1))

val candidate (budget:nat) (x y value:int)
  : Lemma (requires
      (if y < 0 then
         value == (if x = 1 then 1 else if x = -1 then (if y%2 = 0 then 1 else -1) else 0)
       else P.square_budget budget x y == Some value))
      (ensures value == exp x y)

val old_nested_rule_is_invalid ()
  : Lemma (exp (exp 2 (-1)) (-1) <> exp 2 ((-1)*(-1)))

val old_common_base_rule_is_invalid ()
  : Lemma (exp 2 (-1) * exp 2 1 <> exp 2 ((-1)+1))
