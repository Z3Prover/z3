module Z3ArithTranscendentals

open FStar.Real
module C = Z3.Complex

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
