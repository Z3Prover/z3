module Z3.Arith.Real.Power.Composition

open FStar.Real
module G = Z3.Arith.Real.Power.Graphs
module I = Z3.Arith.Real.Power.Integer
module K = Z3.Arith.Swine.Power
module N = Z3.Arith.Rewriter.Power
module R = Z3.Arith.Real.Power

#set-options "--fuel 0 --ifuel 0 --z3rlimit 10 --smtencoding.nl_arith_repr native"

let inverse_product (x y:real)
  : Lemma (R.inverse (x *. y) == R.inverse x *. R.inverse y) =
  if x == zero || y == zero then R.inverse_zero ()
  else (
    R.inverse_nonzero x;
    R.inverse_nonzero y;
    assert (x *. y =!= zero);
    R.inverse_nonzero (x *. y);
    assert ((one /. x *. (one /. y)) *. (x *. y) == one);
    R.field_fraction_equivalent (one /. x *. (one /. y)) one one (x *. y))

#push-options "--fuel 1"
let rec inverse_power (x:real) (n:nat)
  : Lemma (N.ipow (R.inverse x) n == R.inverse (N.ipow x n)) (decreases n) =
  if n = 0 then R.inverse_one ()
  else (
    inverse_power x (n - 1);
    inverse_product x (N.ipow x (n - 1)))
#pop-options

let integral_composition (c:R.classifier) (x:real) (m:pos) (n:int{n <> 0})
  : Lemma (R.power c (R.power c x (of_int m)) (of_int n) ==
           R.power c x (of_int (m * n))) =
  R.natural_bridge c x m;
  if n > 0 then (
    R.natural_bridge c (R.power c x (of_int m)) n;
    N.power_merge x m n;
    R.natural_bridge c x (m * n))
  else (
    assert (m * n == -(m * (-n)));
    assert (of_int (m * n) == zero -. of_int (m * (-n)));
    R.negative_integer c (R.power c x (of_int m)) (-n);
    N.power_merge x m (-n);
    R.negative_integer c x (m * (-n)))

let lemma_root_cube (x:real)
  : Lemma (G.rational_graph x (N.ipow (G.root x 2) 3) 3 2) =
  G.root_satisfies x 2;
  if x >=. zero then (
    G.natural_nonnegative (G.root x 2) 3;
    N.power_merge (G.root x 2) 3 2;
    N.power_merge (G.root x 2) 2 3)
  else N.power_zero_base 3

let split_three_halves (c:R.classifier) (x:real)
  : Lemma (R.power c x (3.0R /. 2.0R) ==
           R.power c (R.power c x (one /. 2.0R)) 3.0R) =
  let r = R.normalize 3 2 in
  assert_norm ((R.normalize 3 2).numerator == 3 /\ (R.normalize 3 2).denominator == 2);
  R.normalize_value 3 2;
  lemma_root_cube x;
  G.exact_rational_refinement c x r (N.ipow (G.root x 2) 3);
  G.root_is_total_power c x 2;
  R.natural_bridge c (G.root x 2) 3

let exact_natural_root (c:R.classifier) (a k:nat) (q:pos)
  : Lemma (requires K.power k q == a)
          (ensures R.power c (of_int a) (one /. of_int q) == of_int k) =
  I.natural_cast k q;
  assert (G.root_graph (of_int a) q (of_int k));
  G.exact_root_refinement (of_int a) q (of_int k);
  G.root_is_total_power c (of_int a) q
