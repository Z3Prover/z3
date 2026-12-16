module Z3ArithTranscendentals

open FStar.Real
module C = Z3.Complex
module ID = FStar.IndefiniteDescription

#set-options "--fuel 1 --ifuel 0 --z3rlimit 10 --smtencoding.elim_box true --smtencoding.nl_arith_repr native"

let ln (b:analytic_basis) (outside:real -> GTot real) (x:real)
  : GTot (y:real{(x >. 0.0R ==> exp b y == x) /\
                 (x <=. 0.0R ==> y == outside x)}) =
  if ID.strong_excluded_middle (x >. 0.0R)
  then (
    b.law_real_range x;
    ID.indefinite_description_ghost real (fun y -> exp b y == x))
  else outside x

#push-options "--using_facts_from 'Prims FStar.Real' --fuel 0 --ifuel 0"
let lemma_positive_idempotent (x:real)
  : Lemma (requires x >. 0.0R /\ x *. x == x) (ensures x == 1.0R) = ()
let lemma_half_turn (s c:real)
  : Lemma (requires s >. 0.0R /\ c *. c -. s *. s == 0.0R -. 1.0R /\
                    c *. s +. s *. c == 0.0R)
          (ensures s == 1.0R /\ c == 0.0R) =
  assert (c == 0.0R);
  assert (s *. s == 1.0R)
let lemma_quotient_signs (x y:real)
  : Lemma (requires ~(y == 0.0R))
          (ensures (0.0R -. x) /. (0.0R -. y) == x /. y) = ()
#pop-options

let lemma_exponential_zero (b:analytic_basis) =
  b.law_real_axis 0.0R;
  b.law_add C.zero C.zero;
  assert_norm (C.embed 0.0R == C.zero /\ C.add C.zero C.zero == C.zero);
  C.lemma_multiply_components (b.exponential C.zero) (b.exponential C.zero);
  lemma_positive_idempotent (b.exponential C.zero).re;
  C.lemma_extensional (b.exponential C.zero) C.one
let lemma_exp_zero (b:analytic_basis) = lemma_exponential_zero b
let lemma_exp_positive (b:analytic_basis) (x:real) = b.law_real_axis x
let lemma_exp_add (b:analytic_basis) (x y:real) =
  b.law_real_axis x;
  b.law_real_axis y;
  C.lemma_embedding x y;
  b.law_add (C.embed x) (C.embed y);
  C.lemma_multiply_components (b.exponential (C.embed x)) (b.exponential (C.embed y))
let lemma_exp_injective (b:analytic_basis) (x y:real) =
  b.law_real_order x y;
  b.law_real_order y x
let lemma_ln_positive (b:analytic_basis) (outside:real -> GTot real) (x:real) = ()
let lemma_ln_outside (b:analytic_basis) (outside:real -> GTot real) (x:real) = ()
let lemma_ln_exp (b:analytic_basis) (outside:real -> GTot real) (x:real) =
  lemma_exp_positive b x;
  lemma_ln_positive b outside (exp b x);
  lemma_exp_injective b (ln b outside (exp b x)) x
let lemma_ln_one (b:analytic_basis) (outside:real -> GTot real) =
  lemma_exp_zero b;
  lemma_ln_exp b outside 0.0R
let lemma_trig_zero (b:analytic_basis) (q:C.quotient) =
  lemma_exponential_zero b;
  assert_norm (imaginary 0.0R == C.zero);
  assert (q.apply 0.0R 1.0R == 0.0R /. 1.0R)
let lemma_trig_negative (b:analytic_basis) (x:real) =
  b.law_conjugate (imaginary x);
  assert_norm (C.conjugate (imaginary x) == imaginary (0.0R -. x))
let lemma_trig_add (b:analytic_basis) (x y:real) =
  b.law_add (imaginary x) (imaginary y);
  assert_norm (C.add (imaginary x) (imaginary y) == imaginary (x +. y));
  C.lemma_multiply_components (b.exponential (imaginary x)) (b.exponential (imaginary y))
let lemma_trig_circle (b:analytic_basis) (x:real) =
  lemma_trig_zero b (C.quotient_model (fun _ -> 0.0R));
  lemma_trig_negative b x;
  lemma_trig_add b x (0.0R -. x)
let lemma_trig_pi (b:analytic_basis) = b.law_pi ()
let lemma_trig_half_pi (b:analytic_basis) =
  let h = b.pi /. 2.0R in
  assert (0.0R <. h /\ h <. b.pi /\ h +. h == b.pi);
  b.law_upper_semicircle h;
  lemma_trig_add b h h;
  lemma_trig_pi b;
  lemma_half_turn (sin b h) (cos b h)
let lemma_trig_pi_shift (b:analytic_basis) (x:real) =
  lemma_trig_pi b;
  lemma_trig_add b x b.pi
let lemma_trig_period (b:analytic_basis) (x:real) =
  lemma_trig_pi_shift b x;
  lemma_trig_pi_shift b (x +. b.pi);
  assert ((x +. b.pi) +. b.pi == x +. 2.0R *. b.pi)
let lemma_trig_phase (b:analytic_basis) (x:real) =
  lemma_trig_half_pi b;
  lemma_trig_add b x (b.pi /. 2.0R)
let lemma_tan_expansion (b:analytic_basis) (q:C.quotient) (x:real) = ()
let lemma_tan_period (b:analytic_basis) (q:C.quotient) (x:real) =
  lemma_trig_period b x
let lemma_tan_pi_shift (b:analytic_basis) (q:C.quotient) (x:real) =
  lemma_trig_pi_shift b x;
  lemma_quotient_signs (sin b x) (cos b x)
