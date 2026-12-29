module Z3.Arith.Real.Power.Composition

open FStar.Real
module K = Z3.Arith.Swine.Power
module N = Z3.Arith.Rewriter.Power
module R = Z3.Arith.Real.Power

#set-options "--fuel 0 --ifuel 0 --z3rlimit 10 --smtencoding.nl_arith_repr native"

val inverse_product (x y:real)
  : Lemma (R.inverse (x *. y) == R.inverse x *. R.inverse y)

val inverse_power (x:real) (n:nat)
  : Lemma (N.ipow (R.inverse x) n == R.inverse (N.ipow x n))

val integral_composition (c:R.classifier) (x:real) (m:pos) (n:int{n <> 0})
  : Lemma (R.power c (R.power c x (of_int m)) (of_int n) ==
           R.power c x (of_int (m * n)))

val split_three_halves (c:R.classifier) (x:real)
  : Lemma (R.power c x (3.0R /. 2.0R) ==
           R.power c (R.power c x (one /. 2.0R)) 3.0R)

val exact_natural_root (c:R.classifier) (a k:nat) (q:pos)
  : Lemma (requires K.power k q == a)
          (ensures R.power c (of_int a) (one /. of_int q) == of_int k)
