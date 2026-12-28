module Z3.Arith.Real.Power

open FStar.Real
module G = FStar.Rational.Gcd
module A = FStar.Math.Pow
module N = Z3.Arith.Rewriter.Power

#set-options "--fuel 2 --ifuel 0 --z3rlimit 10 --smtencoding.nl_arith_repr native"

(* A logical, non-extractable model, not an implementation of a real-number
   decision procedure. Positive-base analysis is FStar.Math.Pow. The OTHER
   dependency is explicit: a total, correct rational/irrational classifier.
   No inhabitant of [classifier] is postulated or constructed here.
   In particular this file does not prove that classification is computable.
   The record representation below contains a checked lowest-terms condition;
   "rational" must not mean an arbitrary unreduced numerator/denominator. *)

type fraction = {
  numerator: int;
  denominator: d:pos{G.reduced numerator d}
}

let value (r:fraction) : real =
  of_int r.numerator /. of_int r.denominator

let normalize (p:int) (q:pos) : fraction =
  G.reduce_ok p q;
  let g = G.gcd p q in
  { numerator = p / g; denominator = q / g }

(* Keep cast normalization and field division separate from fraction/gcd
   normalization. In particular do not unfold [normalize] into this query. *)
#push-options "--fuel 0 --ifuel 0"
val integer_product_cast (a b:int)
  : Lemma (of_int (a*b) == of_int a *. of_int b)

val field_fraction_equivalent
    (a:real) (b:real{b =!= zero}) (u:real) (v:real{v =!= zero})
  : Lemma (requires a *. v == u *. b)
          (ensures a /. b == u /. v)

#pop-options

val normalize_value (p:int) (q:pos)
  : Lemma (value (normalize p q) == of_int p /. of_int q)

val fraction_unique (r s:fraction)
  : Lemma (requires value r == value s)
          (ensures r == s)

#push-options "--fuel 0 --ifuel 0"
val normalize_equivalent (p u:int) (q v:pos)
  : Lemma (requires p*v == u*q)
          (ensures normalize p q == normalize u v)

#pop-options

let integral (p:int) : fraction =
  G.reduced_den_one p;
  { numerator = p; denominator = 1 }

val integral_value (p:int) : Lemma (value (integral p) == of_int p)

val integral_fields (p:int)
  : Lemma ((integral p).numerator == p /\ (integral p).denominator == 1)

val reduced_unit (q:pos) : Lemma (G.reduced 1 q)

let unit_fraction (q:pos) : fraction =
  reduced_unit q;
  { numerator = 1; denominator = q }

val unit_value (q:pos)
  : Lemma (value (unit_fraction q) == one /. of_int q)

val reduced_neg (p:int) (q:pos)
  : Lemma (G.reduced (-p) q == G.reduced p q)

let negate (r:fraction) : fraction =
  reduced_neg r.numerator r.denominator;
  { numerator = -r.numerator; denominator = r.denominator }

val negate_value (r:fraction)
  : Lemma (value (negate r) == zero -. value r)

val negation_nonzero (y:real{y =!= zero})
  : Lemma (zero -. y =!= zero)

#set-options "--ifuel 1"

type classification =
  | Rational : fraction -> classification
  | Irrational : classification

let represents (c:classification) (y:real) : prop =
  match c with
  | Rational r -> value r == y
  | Irrational -> forall (r:fraction). value r =!= y

type classifier =
  c:(real -> GTot classification){forall (y:real). represents (c y) y}

val rational_value (c:classifier) (y:real) (r:fraction)
  : Lemma (requires c y == Rational r)
          (ensures value r == y)

val negate_fields (r:fraction)
  : Lemma ((negate r).numerator == -r.numerator /\
           (negate r).denominator == r.denominator)

val classify_rational (c:classifier) (r:fraction)
  : Lemma (c (value r) == Rational r)

val classification_consistent (c d:classifier) (y:real)
  : Lemma (c y == d y)

val classify_neg (c:classifier) (y:real)
  : Lemma (c (zero -. y) ==
      (match c y with
       | Rational r -> Rational (negate r)
       | Irrational -> Irrational))

let signed (p:int) (a:real) : real =
  if p % 2 = 0 then a else zero -. a

val signed_even (p:int) (a:real)
  : Lemma (requires p % 2 = 0)
          (ensures signed p a == a)

val negated_base_positive (x:real)
  : Lemma (requires ~(x == zero) /\ ~(x >. zero))
          (ensures zero -. x >. zero)

let power (c:classifier) (x y:real) : GTot real =
  if y == zero then one
  else if x == zero then zero
  else if x >. zero then A.pow x y
  else match c y with
       | Irrational -> zero
       | Rational r ->
         if r.denominator % 2 = 0 then zero
         else (negated_base_positive x; signed r.numerator (A.pow (zero -. x) y))

val zero_exponent (c:classifier) (x:real)
  : Lemma (power c x zero == one)

val zero_base (c:classifier) (y:real)
  : Lemma (power c zero y == (if y == zero then one else zero))

val positive_base (c:classifier) (x:A.rpos) (y:real)
  : Lemma (power c x y == A.pow x y /\ power c x y >. zero)

val one_base (c:classifier) (y:real)
  : Lemma (power c one y == one)

val negative_rational (c:classifier) (x:real{x <. zero}) (r:fraction)
  : Lemma (power c x (value r) ==
      (if r.denominator % 2 = 0 then zero
       else signed r.numerator (A.pow (zero -. x) (value r))))

val negative_irrational (c:classifier) (x:real{x <. zero}) (y:real)
  : Lemma (requires c y == Irrational)
          (ensures power c x y == zero)

let outside_negative_domain (c:classifier) (y:real) : prop =
  match c y with
  | Irrational -> True
  | Rational r -> r.denominator % 2 == 0

val even_fraction_outside (c:classifier) (r:fraction)
  : Lemma (requires r.denominator % 2 == 0)
          (ensures outside_negative_domain c (value r))

val irrational_outside (c:classifier) (y:real)
  : Lemma (requires c y == Irrational)
          (ensures outside_negative_domain c y)

val outside_domain_zero (c:classifier) (x:real{x <. zero}) (y:real)
  : Lemma (requires outside_negative_domain c y)
          (ensures power c x y == zero)

val rational_rewrite (c:classifier) (x:real{x <. zero}) (p:int) (q:pos)
  : Lemma (power c x (of_int p /. of_int q) ==
      (let r = normalize p q in
       if r.denominator % 2 = 0 then zero
       else signed r.numerator
              (A.pow (zero -. x) (of_int p /. of_int q))))

val congruence (c:classifier) (x u y v:real)
  : Lemma (requires x == u /\ y == v)
          (ensures power c x y == power c u v)

val independent_of_classifier (c d:classifier) (x y:real)
  : Lemma (power c x y == power d x y)

let inverse (x:real) : GTot real =
  if x == zero then zero else one /. x

val inverse_zero () : Lemma (inverse zero == zero)

val inverse_one () : Lemma (inverse one == one)

val inverse_nonzero (x:real{x =!= zero})
  : Lemma (inverse x == one /. x)

#push-options "--fuel 0 --ifuel 0"
val field_negative_reciprocal (a:real{a =!= zero})
  : Lemma (one /. (zero -. a) == zero -. (one /. a))

#pop-options

val signed_reciprocal (p:int) (a:A.rpos)
  : Lemma (signed (-p) (one /. a) == inverse (signed p a))

#push-options "--fuel 0 --ifuel 1"
val reciprocal_at_zero_exponent (c:classifier) (x:real)
  : Lemma (power c x (zero -. zero) == inverse (power c x zero))

val reciprocal_at_zero_base (c:classifier) (y:real{y =!= zero})
  : Lemma (power c zero (zero -. y) == inverse (power c zero y))

val reciprocal_at_positive_base (c:classifier) (x:A.rpos) (y:real)
  : Lemma (power c x (zero -. y) == inverse (power c x y))

val reciprocal_at_irrational (c:classifier) (x:real{x <. zero}) (y:real)
  : Lemma (requires c y == Irrational)
          (ensures power c x (zero -. y) == inverse (power c x y))

val reciprocal_at_even_fraction (c:classifier) (x:real{x <. zero})
    (r:fraction{r.denominator%2 == 0})
  : Lemma (power c x (zero -. value r) == inverse (power c x (value r)))

val reciprocal_at_odd_fraction (c:classifier) (x:real{x <. zero})
    (r:fraction{r.denominator%2 <> 0})
  : Lemma (power c x (zero -. value r) == inverse (power c x (value r)))

val reciprocal_at_fraction (c:classifier) (x:real{x <. zero}) (r:fraction)
  : Lemma (power c x (zero -. value r) == inverse (power c x (value r)))

val reciprocal_at_negative_base (c:classifier) (x:real{x <. zero}) (y:real)
  : Lemma (power c x (zero -. y) == inverse (power c x y))

val reciprocal (c:classifier) (x y:real)
  : Lemma (power c x (zero -. y) == inverse (power c x y))

#pop-options

val guarded_reciprocal (c:classifier) (x y:real)
  : Lemma (requires power c x y =!= zero)
          (ensures power c x (zero -. y) == one /. power c x y)

val positive_nested (c:classifier) (x:A.rpos) (y z:real)
  : Lemma (power c (power c x y) z == power c x (y *. z))

val natural_positive (x:A.rpos) (n:nat)
  : Lemma (ensures A.pow x (of_int n) == N.ipow x n)


val natural_sign (x:real) (n:nat)
  : Lemma (ensures N.ipow (zero -. x) n == signed n (N.ipow x n))


val natural_bridge (c:classifier) (x:real) (n:nat)
  : Lemma (power c x (of_int n) == N.ipow x n)

val negative_integer (c:classifier) (x:real) (n:pos)
  : Lemma (power c x (zero -. of_int n) == inverse (N.ipow x n))

val one_exponent (c:classifier) (x:real)
  : Lemma (power c x one == x)
