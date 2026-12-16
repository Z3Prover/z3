module Z3ArithTranscendentals

open FStar.Real
module C = Z3.Complex
module S = FStar.Math.Sqrt
module ID = FStar.IndefiniteDescription

#set-options "--fuel 1 --ifuel 0 --z3rlimit 10 --smtencoding.elim_box true --smtencoding.nl_arith_repr native"

// Standard complex-exponential laws; analytic existence is an explicit assumption.
// Reference: mathlib4 c48396450d36e62dabf46953aa0e1345ad907b0d,
// Analysis/Complex/Exponential and Analysis/SpecialFunctions/Trigonometric/Basic.
noeq type analytic_basis = {
  exponential: C.number -> GTot C.number;
  law_add: z:C.number -> w:C.number ->
    Lemma (exponential (C.add z w) == C.multiply (exponential z) (exponential w));
  law_conjugate: z:C.number ->
    Lemma (exponential (C.conjugate z) == C.conjugate (exponential z));
  law_real_axis: x:real ->
    Lemma ((exponential (C.embed x)).im == 0.0R /\
           (exponential (C.embed x)).re >. 0.0R);
  law_real_order: x:real -> y:real ->
    Lemma (x <. y <==> (exponential (C.embed x)).re <. (exponential (C.embed y)).re);
  law_real_range: y:real{y >. 0.0R} ->
    Lemma (exists x. (exponential (C.embed x)).re == y);
  pi: p:real{p >. 0.0R};
  law_pi: unit ->
    Lemma (exponential { C.re = 0.0R; C.im = pi } == C.negate C.one);
  law_upper_semicircle: x:real{0.0R <. x /\ x <. pi} ->
    Lemma ((exponential { C.re = 0.0R; C.im = x }).im >. 0.0R);
}

let imaginary (x:real) : C.number = { C.re = 0.0R; C.im = x }
let exp (b:analytic_basis) (x:real) : GTot real = (b.exponential (C.embed x)).re
let sin (b:analytic_basis) (x:real) : GTot real = (b.exponential (imaginary x)).im
let cos (b:analytic_basis) (x:real) : GTot real = (b.exponential (imaginary x)).re
let tan (b:analytic_basis) (q:C.quotient) (x:real) : GTot real =
  q.apply (sin b x) (cos b x)

// Log is the positive-range inverse; its values elsewhere remain caller-selected.
val ln (b:analytic_basis) (outside:real -> GTot real) (x:real)
  : GTot (y:real{(x >. 0.0R ==> exp b y == x) /\
                 (x <=. 0.0R ==> y == outside x)})

val lemma_exponential_zero (b:analytic_basis) : Lemma (b.exponential C.zero == C.one)
val lemma_exp_zero (b:analytic_basis) : Lemma (exp b 0.0R == 1.0R)
val lemma_exp_positive (b:analytic_basis) (x:real) : Lemma (exp b x >. 0.0R)
val lemma_exp_add (b:analytic_basis) (x y:real)
  : Lemma (exp b (x +. y) == exp b x *. exp b y)
val lemma_exp_injective (b:analytic_basis) (x y:real)
  : Lemma (requires exp b x == exp b y) (ensures x == y)
val lemma_ln_positive (b:analytic_basis) (outside:real -> GTot real) (x:real)
  : Lemma (requires x >. 0.0R) (ensures exp b (ln b outside x) == x)
val lemma_ln_outside (b:analytic_basis) (outside:real -> GTot real) (x:real)
  : Lemma (requires x <=. 0.0R) (ensures ln b outside x == outside x)
val lemma_ln_exp (b:analytic_basis) (outside:real -> GTot real) (x:real)
  : Lemma (ln b outside (exp b x) == x)
val lemma_ln_one (b:analytic_basis) (outside:real -> GTot real)
  : Lemma (ln b outside 1.0R == 0.0R)
val lemma_trig_zero (b:analytic_basis) (q:C.quotient)
  : Lemma (sin b 0.0R == 0.0R /\ cos b 0.0R == 1.0R /\ tan b q 0.0R == 0.0R)
val lemma_trig_negative (b:analytic_basis) (x:real)
  : Lemma (sin b (0.0R -. x) == 0.0R -. sin b x /\ cos b (0.0R -. x) == cos b x)
val lemma_trig_add (b:analytic_basis) (x y:real)
  : Lemma (sin b (x +. y) == sin b x *. cos b y +. cos b x *. sin b y /\
           cos b (x +. y) == cos b x *. cos b y -. sin b x *. sin b y)
val lemma_trig_circle (b:analytic_basis) (x:real)
  : Lemma (sin b x *. sin b x +. cos b x *. cos b x == 1.0R)
val lemma_trig_pi (b:analytic_basis)
  : Lemma (sin b b.pi == 0.0R /\ cos b b.pi == 0.0R -. 1.0R)
val lemma_trig_half_pi (b:analytic_basis)
  : Lemma (sin b (b.pi /. 2.0R) == 1.0R /\ cos b (b.pi /. 2.0R) == 0.0R)
val lemma_trig_pi_shift (b:analytic_basis) (x:real)
  : Lemma (sin b (x +. b.pi) == 0.0R -. sin b x /\
           cos b (x +. b.pi) == 0.0R -. cos b x)
val lemma_trig_period (b:analytic_basis) (x:real)
  : Lemma (sin b (x +. 2.0R *. b.pi) == sin b x /\
           cos b (x +. 2.0R *. b.pi) == cos b x)
val lemma_trig_phase (b:analytic_basis) (x:real)
  : Lemma (sin b (x +. b.pi /. 2.0R) == cos b x /\
           cos b (x +. b.pi /. 2.0R) == 0.0R -. sin b x)
val lemma_tan_expansion (b:analytic_basis) (q:C.quotient) (x:real)
  : Lemma (tan b q x == q.apply (sin b x) (cos b x))
val lemma_tan_period (b:analytic_basis) (q:C.quotient) (x:real)
  : Lemma (tan b q (x +. 2.0R *. b.pi) == tan b q x)
val lemma_tan_pi_shift (b:analytic_basis) (q:C.quotient) (x:real)
  : Lemma (requires ~(cos b x == 0.0R)) (ensures tan b q (x +. b.pi) == tan b q x)

let unit_interval (x:real) = 0.0R -. 1.0R <=. x /\ x <=. 1.0R
let principal_closed (b:analytic_basis) (x:real) =
  0.0R -. b.pi /. 2.0R <=. x /\ x <=. b.pi /. 2.0R
let principal_open (b:analytic_basis) (x:real) =
  0.0R -. b.pi /. 2.0R <. x /\ x <. b.pi /. 2.0R

// Principal order isomorphisms, not assumptions of individual rewrite results.
// Reference: mathlib4 at the commit above, Trigonometric/Inverse and Arctan.
noeq type principal_basis (b:analytic_basis) = {
  sin_order: x:real -> y:real ->
    Lemma (requires principal_closed b x /\ principal_closed b y)
          (ensures (sin b x <. sin b y <==> x <. y));
  sin_range: x:real{unit_interval x} ->
    Lemma (exists y. principal_closed b y /\ sin b y == x);
  tan_order: x:real -> y:real ->
    Lemma (requires principal_open b x /\ principal_open b y)
          (ensures (sin b x *. cos b y <. sin b y *. cos b x <==> x <. y));
  tan_range: x:real ->
    Lemma (exists y. principal_open b y /\ sin b y == x *. cos b y);
}

val asin (b:analytic_basis) (p:principal_basis b) (outside:real -> GTot real) (x:real)
  : GTot (y:real{
      (unit_interval x ==> principal_closed b y /\ sin b y == x) /\
      (x >. 1.0R ==> y == outside x) /\
      (x <. 0.0R -. 1.0R ==> y == 0.0R -. outside (0.0R -. x))})
val acos (b:analytic_basis) (p:principal_basis b) (outside:real -> GTot real) (x:real)
  : GTot (y:real{
      (unit_interval x ==> y == b.pi /. 2.0R -. asin b p (fun _ -> 0.0R) x /\
                          0.0R <=. y /\ y <=. b.pi /\ cos b y == x) /\
      (~(unit_interval x) ==> y == outside x)})
val atan (b:analytic_basis) (p:principal_basis b) (x:real)
  : GTot (y:real{principal_open b y /\ sin b y == x *. cos b y})

val lemma_asin_unique (b:analytic_basis) (p:principal_basis b)
  (outside:real -> GTot real) (x:real{unit_interval x}) (y:real)
  : Lemma (requires principal_closed b y /\ sin b y == x)
          (ensures asin b p outside x == y)
val lemma_atan_unique (b:analytic_basis) (p:principal_basis b) (x y:real)
  : Lemma (requires principal_open b y /\ sin b y == x *. cos b y)
          (ensures atan b p x == y)
val lemma_inverse_trig_compositions (b:analytic_basis) (p:principal_basis b)
  (outside:real -> GTot real) (x:real{unit_interval x})
  : Lemma (sin b (asin b p outside x) == x /\ cos b (acos b p outside x) == x)
val lemma_sin_acos (b:analytic_basis) (p:principal_basis b)
  (outside:real -> GTot real) (x:real{unit_interval x})
  : Lemma (sin b (acos b p outside x) == S.sqrt (1.0R -. x *. x))
val lemma_tan_atan (b:analytic_basis) (p:principal_basis b) (q:C.quotient) (x:real)
  : Lemma (tan b q (atan b p x) == x)
val lemma_asin_odd (b:analytic_basis) (p:principal_basis b)
  (outside:real -> GTot real) (x:real)
  : Lemma (asin b p outside (0.0R -. x) == 0.0R -. asin b p outside x)
val lemma_atan_odd (b:analytic_basis) (p:principal_basis b) (x:real)
  : Lemma (atan b p (0.0R -. x) == 0.0R -. atan b p x)
val lemma_inverse_trig_zero (b:analytic_basis) (p:principal_basis b)
  (outside:real -> GTot real)
  : Lemma (asin b p outside 0.0R == 0.0R /\ acos b p outside 0.0R == b.pi /. 2.0R /\
           acos b p outside 1.0R == 0.0R /\ atan b p 0.0R == 0.0R)
val lemma_exact_sixths (b:analytic_basis)
  : Lemma (sin b (b.pi /. 6.0R) == 1.0R /. 2.0R /\
           cos b (b.pi /. 6.0R) == S.sqrt 3.0R /. 2.0R /\
           sin b (b.pi /. 3.0R) == S.sqrt 3.0R /. 2.0R /\
           cos b (b.pi /. 3.0R) == 1.0R /. 2.0R)
val lemma_exact_quarters (b:analytic_basis)
  : Lemma (sin b (b.pi /. 4.0R) == S.sqrt (1.0R /. 2.0R) /\
           cos b (b.pi /. 4.0R) == S.sqrt (1.0R /. 2.0R) /\
           S.sqrt (1.0R /. 2.0R) == S.sqrt 2.0R /. 2.0R)
val lemma_exact_twelfths (b:analytic_basis)
  : Lemma (sin b (b.pi /. 12.0R) == (S.sqrt 6.0R -. S.sqrt 2.0R) /. 4.0R /\
           cos b (b.pi /. 12.0R) == (S.sqrt 6.0R +. S.sqrt 2.0R) /. 4.0R /\
           sin b (5.0R *. b.pi /. 12.0R) == (S.sqrt 6.0R +. S.sqrt 2.0R) /. 4.0R /\
           cos b (5.0R *. b.pi /. 12.0R) == (S.sqrt 6.0R -. S.sqrt 2.0R) /. 4.0R)
let rec twelfth_values (k:nat) : GTot (real & real) (decreases k) =
  if k >= 6 then (
    let s, c = twelfth_values (k - 6) in c, 0.0R -. s)
  else match k with
  | 0 -> 0.0R, 1.0R
  | 1 -> (S.sqrt 6.0R -. S.sqrt 2.0R) /. 4.0R, (S.sqrt 6.0R +. S.sqrt 2.0R) /. 4.0R
  | 2 -> 1.0R /. 2.0R, S.sqrt 3.0R /. 2.0R
  | 3 -> S.sqrt (1.0R /. 2.0R), S.sqrt (1.0R /. 2.0R)
  | 4 -> S.sqrt 3.0R /. 2.0R, 1.0R /. 2.0R
  | _ -> (S.sqrt 6.0R +. S.sqrt 2.0R) /. 4.0R, (S.sqrt 6.0R -. S.sqrt 2.0R) /. 4.0R
val lemma_twelfth_values (b:analytic_basis) (k:nat)
  : Lemma (let s, c = twelfth_values k in
           sin b (of_int k *. b.pi /. 12.0R) == s /\
           cos b (of_int k *. b.pi /. 12.0R) == c)
val lemma_exact_tangent (b:analytic_basis) (q:C.quotient) (x s c:real)
  : Lemma (requires sin b x == s /\ cos b x == c /\ ~(c == 0.0R))
          (ensures tan b q x == s /. c)
val lemma_tan_twelfth_values (b:analytic_basis) (q:C.quotient) (k:nat)
  : Lemma (requires (let _, c = twelfth_values k in ~(c == 0.0R)))
          (ensures (let s, c = twelfth_values k in
                    tan b q (of_int k *. b.pi /. 12.0R) == s /. c))
val lemma_inverse_trig_special (b:analytic_basis) (p:principal_basis b)
  (outside:real -> GTot real)
  : Lemma (asin b p outside 1.0R == b.pi /. 2.0R /\
           asin b p outside (0.0R -. 1.0R) == 0.0R -. b.pi /. 2.0R /\
           asin b p outside (1.0R /. 2.0R) == b.pi /. 6.0R /\
           asin b p outside (0.0R -. 1.0R /. 2.0R) == 0.0R -. b.pi /. 6.0R /\
           acos b p outside (0.0R -. 1.0R) == b.pi /\
           acos b p outside (1.0R /. 2.0R) == b.pi /. 3.0R /\
           acos b p outside (0.0R -. 1.0R /. 2.0R) == 2.0R *. b.pi /. 3.0R /\
           atan b p 1.0R == b.pi /. 4.0R /\
           atan b p (0.0R -. 1.0R) == 0.0R -. b.pi /. 4.0R)

let sinh (b:analytic_basis) (x:real) : GTot real =
  (exp b x -. exp b (0.0R -. x)) /. 2.0R
let cosh (b:analytic_basis) (x:real) : GTot real =
  (exp b x +. exp b (0.0R -. x)) /. 2.0R
let tanh (b:analytic_basis) (q:C.quotient) (x:real) : GTot real =
  q.apply (sinh b x) (cosh b x)
let asinh (b:analytic_basis) (x:real) : GTot real =
  ln b (fun _ -> 0.0R) (x +. S.sqrt (1.0R +. x *. x))
let acosh (b:analytic_basis) (outside:real -> GTot real) (x:real) : GTot real =
  if ID.strong_excluded_middle (x >=. 1.0R)
  then ln b (fun _ -> 0.0R) (x +. S.sqrt (x *. x -. 1.0R))
  else outside x
let atanh (b:analytic_basis) (outside:real -> GTot real) (x:real) : GTot real =
  if ID.strong_excluded_middle (0.0R -. 1.0R <. x /\ x <. 1.0R)
  then ln b (fun _ -> 0.0R) ((1.0R +. x) /. (1.0R -. x)) /. 2.0R
  else outside x

val lemma_cosh_positive (b:analytic_basis) (x:real) : Lemma (cosh b x >. 0.0R)
val lemma_hyperbolic_parity (b:analytic_basis) (q:C.quotient) (x:real)
  : Lemma (sinh b (0.0R -. x) == 0.0R -. sinh b x /\
           cosh b (0.0R -. x) == cosh b x /\
           tanh b q (0.0R -. x) == 0.0R -. tanh b q x)
val lemma_tanh_range (b:analytic_basis) (q:C.quotient) (x:real)
  : Lemma (0.0R -. 1.0R <. tanh b q x /\ tanh b q x <. 1.0R)
val lemma_sinh_asinh (b:analytic_basis) (x:real) : Lemma (sinh b (asinh b x) == x)
val lemma_cosh_acosh (b:analytic_basis) (outside:real -> GTot real) (x:real{x >=. 1.0R})
  : Lemma (cosh b (acosh b outside x) == x)
val lemma_tanh_atanh (b:analytic_basis) (q:C.quotient)
  (outside:real -> GTot real) (x:real{0.0R -. 1.0R <. x /\ x <. 1.0R})
  : Lemma (tanh b q (atanh b outside x) == x)
val lemma_hyperbolic_zero (b:analytic_basis) (q:C.quotient) (outside:real -> GTot real)
  : Lemma (sinh b 0.0R == 0.0R /\ cosh b 0.0R == 1.0R /\ tanh b q 0.0R == 0.0R /\
           asinh b 0.0R == 0.0R /\ acosh b outside 1.0R == 0.0R /\
           atanh b outside 0.0R == 0.0R)

// Optional compatibility at the two unit-numerator poles; not a universal /0 axiom.
let tangent_pole_compatible (q:C.quotient) =
  q.apply 1.0R 0.0R == q.apply (0.0R -. 1.0R) 0.0R
val lemma_tan_pi_shift_compatible (b:analytic_basis) (q:C.quotient) (x:real)
  : Lemma (requires tangent_pole_compatible q)
          (ensures tan b q (x +. b.pi) == tan b q x)
val lemma_tan_integer_pi_period (b:analytic_basis) (q:C.quotient) (x:real) (k:int)
  : Lemma (requires ~(cos b x == 0.0R) \/ tangent_pole_compatible q)
          (ensures tan b q (x +. of_int k *. b.pi) == tan b q x)
