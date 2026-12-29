module Z3.Arith.Power.Saturation

open FStar.Real
module N = Z3.Arith.Rewriter.Power
module P = FStar.Math.Pow
module R = Z3.Arith.Power.Preprocessing

(* Literal-for-literal clauses from powers::check, before and after the
   correction. x0 and n are model constants; x, y and r remain universally
   quantified. A concrete model value never fixes the exponent in a clause. *)
let lower_old (x y r x0:real) (n:nat) : prop =
  x <. x0 \/ y <. of_int n \/ r >=. N.ipow x0 n

let upper_old (x y r x0:real) (n:nat) : prop =
  x <=. zero \/ x >. x0 \/ y >. of_int n \/ r <=. N.ipow x0 n

let lower_fixed (x y r x0:real) (n:nat) : prop =
  if x0 >=. one then lower_old x y r x0 n
  else x <. x0 \/ y >. of_int n \/ y <. zero \/ r >=. N.ipow x0 n

let upper_fixed (x y r x0:real) (n:nat) : prop =
  if x0 >=. one then
    x <=. zero \/ x >. x0 \/ y >. of_int n \/ y <. zero \/ r <=. N.ipow x0 n
  else x <=. zero \/ x >. x0 \/ y <. of_int n \/ r <=. N.ipow x0 n

val integer_one (n:nat) : Lemma (N.ipow one n == one)

val integer_ge_one (x:real) (n:nat)
  : Lemma (requires x >=. one) (ensures N.ipow x n >=. one)

val integer_le_one (x:real) (n:nat)
  : Lemma (requires zero <. x /\ x <=. one)
          (ensures N.ipow x n <=. one)

val lower_fixed_sound (x:P.rpos) (y r:real) (x0:P.rpos) (n:nat)
  : Lemma (requires r == P.pow x y)
          (ensures lower_fixed x y r x0 n)

val upper_fixed_sound (x:P.rpos) (y r:real) (x0:P.rpos) (n:nat)
  : Lemma (requires r == P.pow x y)
          (ensures upper_fixed x y r x0 n)

val nonpositive_base_clauses (x y r:real) (x0:P.rpos) (n:nat)
  : Lemma (requires x <=. zero)
          (ensures lower_fixed x y r x0 n /\ upper_fixed x y r x0 n)

val old_lower_counterexample ()
  : Lemma (P.pow 0.5R 2.0R == 0.25R /\
           ~(lower_old 0.5R 2.0R (P.pow 0.5R 2.0R) 0.5R 1))

val old_upper_counterexample ()
  : Lemma (P.pow 0.25R 0.5R == 0.5R /\
           ~(upper_old 0.25R 0.5R (P.pow 0.25R 0.5R) 0.25R 1))

val reported_upper_counterexample ()
  : Lemma (P.pow 0.5R 0.5R >. 0.5R /\
           ~(upper_old 0.5R 0.5R (P.pow 0.5R 0.5R) 0.5R 1))

val old_upper_negative_exponent_counterexample ()
  : Lemma (P.pow 0.25R (zero -. one) == 4.0R /\
           ~(upper_old 0.25R (zero -. one) (P.pow 0.25R (zero -. one)) 2.0R 1))

val reversed_lower_without_nonnegative_guard ()
  : Lemma (P.pow 2.0R (zero -. two) == 0.25R /\
           ~(2.0R <. 0.5R \/ (zero -. two) >. 1.0R \/
             P.pow 2.0R (zero -. two) >=. N.ipow 0.5R 1))

val fixed_clauses_keep_counterexamples ()
  : Lemma (lower_fixed 0.5R 2.0R 0.25R 0.5R 1 /\
           upper_fixed 0.25R 0.5R 0.5R 0.25R 1 /\
           upper_fixed 0.25R (zero -. one) 4.0R 2.0R 1 /\
           lower_fixed 2.0R (zero -. two) 0.25R 0.5R 1)

val zero_exponent_clause (x:P.rpos)
  : Lemma (x == zero \/ P.pow x zero == one)

val general_zero_exponent_clause (zero_zero x:real)
  : Lemma (x == zero \/ R.zero_exponent_value zero_zero x == one)

val zero_base_clause (zero_zero y:real)
  : Lemma (y == zero \/ R.zero_base_value zero_zero y == zero)

val positive_result_clause (x:P.rpos) (y:real)
  : Lemma (x <=. zero \/ P.pow x y >. zero)

val negative_exponent_clause (x:P.rpos) (y:real)
  : Lemma (x <=. one \/ y >=. zero \/ P.pow x y <. one)

val positive_exponent_clause (x:P.rpos) (y:real)
  : Lemma (x <=. one \/ y <=. zero \/ P.pow x y >. one)

val exact_point_clause (x:P.rpos) (y r:real) (x0:P.rpos) (n:nat)
  : Lemma (requires r == P.pow x y)
          (ensures x =!= x0 \/ y =!= of_int n \/ r == N.ipow x0 n)

val rational_acceptance (x:P.rpos) (m:pos) (d:pos) (r:P.rpos)
  : Lemma (requires N.ipow r d == N.ipow x m)
          (ensures r == P.pow x (of_int m /. of_int d))

val natural_acceptance (x:P.rpos) (n:nat) (r:real)
  : Lemma (requires r == N.ipow x n)
          (ensures r == P.pow x (of_int n))

noeq type growth_analysis = {
  exponential: real -> real;
  logarithm: real -> real;
  representation: x:P.rpos -> y:real ->
    Lemma (P.pow x y == exponential (y *. logarithm x));
  tangent: t:real -> Lemma (exponential t >=. one +. t);
  log_monotone: x:P.rpos -> z:real{z >=. x} ->
    Lemma (logarithm x <=. logarithm z);
  log_three: unit -> Lemma (logarithm 3.0R >. one)
}

val growth_clause (a:growth_analysis) (x:P.rpos) (y:real)
  : Lemma (x <. 3.0R \/ y <=. zero \/ P.pow x y -. y >. one)
