module Z3ArithTranscendentals

open FStar.Real
module C = Z3.Complex
module ID = FStar.IndefiniteDescription
module S = FStar.Math.Sqrt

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
let lemma_negative_product (x y:real)
  : Lemma (0.0R -. x *. y == (0.0R -. x) *. y) = ()
let lemma_cross_equal (a b c d t:real)
  : Lemma (requires a == t *. b /\ c == t *. d) (ensures a *. d == c *. b) = ()
let lemma_quotient_negate (x y:real)
  : Lemma (requires ~(y == 0.0R)) (ensures (0.0R -. x) /. y == 0.0R -. x /. y) = ()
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

let lemma_sin_nonnegative (b:analytic_basis) (x:real)
  : Lemma (requires 0.0R <=. x /\ x <=. b.pi) (ensures sin b x >=. 0.0R) =
  if ID.strong_excluded_middle (x == 0.0R)
  then lemma_trig_zero b (C.quotient_model (fun _ -> 0.0R))
  else if ID.strong_excluded_middle (x == b.pi)
  then lemma_trig_pi b
  else b.law_upper_semicircle x

let lemma_cos_principal_positive (b:analytic_basis) (x:real)
  : Lemma (requires principal_open b x) (ensures cos b x >. 0.0R) =
  lemma_trig_phase b x;
  b.law_upper_semicircle (x +. b.pi /. 2.0R)

let asin (b:analytic_basis) (p:principal_basis b) (outside:real -> GTot real) (x:real)
  : GTot (y:real{
      (unit_interval x ==> principal_closed b y /\ sin b y == x) /\
      (x >. 1.0R ==> y == outside x) /\
      (x <. 0.0R -. 1.0R ==> y == 0.0R -. outside (0.0R -. x))}) =
  if ID.strong_excluded_middle (unit_interval x) then (
    p.sin_range x;
    ID.indefinite_description_ghost real (fun y -> principal_closed b y /\ sin b y == x))
  else if ID.strong_excluded_middle (x >. 1.0R) then outside x
  else 0.0R -. outside (0.0R -. x)

let acos (b:analytic_basis) (p:principal_basis b) (outside:real -> GTot real) (x:real)
  : GTot (y:real{
      (unit_interval x ==> y == b.pi /. 2.0R -. asin b p (fun _ -> 0.0R) x /\
                          0.0R <=. y /\ y <=. b.pi /\ cos b y == x) /\
      (~(unit_interval x) ==> y == outside x)}) =
  if ID.strong_excluded_middle (unit_interval x) then (
    let a = asin b p (fun _ -> 0.0R) x in
    lemma_trig_negative b a;
    lemma_trig_phase b (0.0R -. a);
    b.pi /. 2.0R -. a)
  else outside x

let atan (b:analytic_basis) (p:principal_basis b) (x:real)
  : GTot (y:real{principal_open b y /\ sin b y == x *. cos b y}) =
  p.tan_range x;
  ID.indefinite_description_ghost real (fun y -> principal_open b y /\ sin b y == x *. cos b y)

#push-options "--using_facts_from 'Prims FStar.Real Z3ArithTranscendentals' --fuel 0 --ifuel 0"
let lemma_asin_unique (b:analytic_basis) (p:principal_basis b)
  (outside:real -> GTot real) (x:real{unit_interval x}) (y:real) =
  let a = asin b p outside x in
  p.sin_order a y;
  p.sin_order y a

let lemma_atan_unique (b:analytic_basis) (p:principal_basis b) (x y:real) =
  let a = atan b p x in
  lemma_cross_equal (sin b a) (cos b a) (sin b y) (cos b y) x;
  p.tan_order a y;
  p.tan_order y a
#pop-options

let lemma_inverse_trig_compositions (b:analytic_basis) (p:principal_basis b)
  (outside:real -> GTot real) (x:real{unit_interval x}) = ()

let lemma_sin_acos (b:analytic_basis) (p:principal_basis b)
  (outside:real -> GTot real) (x:real{unit_interval x}) =
  let a = acos b p outside x in
  lemma_sin_nonnegative b a;
  lemma_trig_circle b a;
  S.sqrt_unique (1.0R -. x *. x) (sin b a)

let lemma_tan_atan (b:analytic_basis) (p:principal_basis b) (q:C.quotient) (x:real) =
  lemma_cos_principal_positive b (atan b p x)

let lemma_asin_odd (b:analytic_basis) (p:principal_basis b)
  (outside:real -> GTot real) (x:real) =
  if ID.strong_excluded_middle (unit_interval x) then (
    let a = asin b p outside x in
    lemma_trig_negative b a;
    lemma_asin_unique b p outside (0.0R -. x) (0.0R -. a))
  else if ID.strong_excluded_middle (x >. 1.0R) then () else ()

#push-options "--using_facts_from 'Prims FStar.Real Z3ArithTranscendentals' --fuel 0 --ifuel 0"
let lemma_atan_odd (b:analytic_basis) (p:principal_basis b) (x:real) =
  let a = atan b p x in
  lemma_trig_negative b a;
  lemma_negative_product x (cos b a);
  lemma_atan_unique b p (0.0R -. x) (0.0R -. a)
#pop-options

let lemma_inverse_trig_zero (b:analytic_basis) (p:principal_basis b)
  (outside:real -> GTot real) =
  lemma_trig_zero b (C.quotient_model (fun _ -> 0.0R));
  lemma_trig_half_pi b;
  lemma_asin_unique b p outside 0.0R 0.0R;
  lemma_asin_unique b p (fun _ -> 0.0R) 0.0R 0.0R;
  lemma_asin_unique b p (fun _ -> 0.0R) 1.0R (b.pi /. 2.0R);
  lemma_atan_unique b p 0.0R 0.0R

#push-options "--using_facts_from 'Prims FStar.Real' --fuel 0 --ifuel 0"
let lemma_sixth_numbers (s c:real)
  : Lemma (requires s >. 0.0R /\ c >. 0.0R /\ s *. s +. c *. c == 1.0R /\
                    s *. (c *. c -. s *. s) +. c *. (s *. c +. c *. s) == 1.0R)
          (ensures s == 1.0R /. 2.0R /\ (2.0R *. c) *. (2.0R *. c) == 3.0R) =
  assert ((2.0R *. s -. 1.0R) *. (2.0R *. s -. 1.0R) *. (s +. 1.0R) == 0.0R);
  assert ((2.0R *. s -. 1.0R) *. (2.0R *. s -. 1.0R) == 0.0R)
let lemma_quarter_numbers (s c:real)
  : Lemma (requires s >. 0.0R /\ c >. 0.0R /\ s *. s +. c *. c == 1.0R /\
                    c *. c -. s *. s == 0.0R)
          (ensures s == c /\ s *. s == 1.0R /. 2.0R) = ()
#pop-options

let lemma_exact_sixths (b:analytic_basis) =
  let a = b.pi /. 6.0R in
  b.law_upper_semicircle a;
  lemma_cos_principal_positive b a;
  lemma_trig_circle b a;
  lemma_trig_add b a a;
  lemma_trig_add b a (a +. a);
  lemma_trig_half_pi b;
  assert (a +. (a +. a) == b.pi /. 2.0R);
  lemma_sixth_numbers (sin b a) (cos b a);
  S.sqrt_unique 3.0R (2.0R *. cos b a);
  lemma_trig_add b a a;
  assert (a +. a == b.pi /. 3.0R)

let lemma_exact_quarters (b:analytic_basis) =
  let a = b.pi /. 4.0R in
  b.law_upper_semicircle a;
  lemma_cos_principal_positive b a;
  lemma_trig_circle b a;
  lemma_trig_add b a a;
  lemma_trig_half_pi b;
  assert (a +. a == b.pi /. 2.0R);
  lemma_quarter_numbers (sin b a) (cos b a);
  S.sqrt_unique (1.0R /. 2.0R) (sin b a);
  S.sqrt_square 2.0R;
  S.sqrt_unique (1.0R /. 2.0R) (S.sqrt 2.0R /. 2.0R)

let lemma_exact_twelfths (b:analytic_basis) =
  lemma_exact_sixths b;
  lemma_exact_quarters b;
  S.sqrt_mul 2.0R 3.0R;
  lemma_trig_negative b (b.pi /. 6.0R);
  lemma_trig_add b (b.pi /. 4.0R) (0.0R -. b.pi /. 6.0R);
  lemma_trig_add b (b.pi /. 4.0R) (b.pi /. 6.0R);
  assert (b.pi /. 4.0R -. b.pi /. 6.0R == b.pi /. 12.0R);
  assert (b.pi /. 4.0R +. b.pi /. 6.0R == 5.0R *. b.pi /. 12.0R)

let rec lemma_twelfth_values (b:analytic_basis) (k:nat)
  : Lemma (let s, c = twelfth_values k in
           sin b (of_int k *. b.pi /. 12.0R) == s /\
           cos b (of_int k *. b.pi /. 12.0R) == c) (decreases k) =
  if k >= 6 then (
    lemma_twelfth_values b (k - 6);
    lemma_trig_phase b (of_int (k - 6) *. b.pi /. 12.0R);
    assert (of_int (k - 6) *. b.pi /. 12.0R +. b.pi /. 2.0R ==
            of_int k *. b.pi /. 12.0R))
  else match k with
  | 0 -> lemma_trig_zero b (C.quotient_model (fun _ -> 0.0R))
  | 1 -> lemma_exact_twelfths b
  | 2 -> lemma_exact_sixths b
  | 3 -> lemma_exact_quarters b
  | 4 -> lemma_exact_sixths b
  | _ -> assert (k = 5); lemma_exact_twelfths b

let lemma_exact_tangent (b:analytic_basis) (q:C.quotient) (x s c:real) = ()

let lemma_tan_twelfth_values (b:analytic_basis) (q:C.quotient) (k:nat) =
  let s, c = twelfth_values k in
  lemma_twelfth_values b k;
  lemma_exact_tangent b q (of_int k *. b.pi /. 12.0R) s c

let lemma_inverse_trig_special (b:analytic_basis) (p:principal_basis b)
  (outside:real -> GTot real) =
  lemma_exact_sixths b;
  lemma_exact_quarters b;
  lemma_trig_half_pi b;
  lemma_asin_unique b p outside 1.0R (b.pi /. 2.0R);
  lemma_asin_unique b p outside (1.0R /. 2.0R) (b.pi /. 6.0R);
  lemma_asin_odd b p outside 1.0R;
  lemma_asin_odd b p outside (1.0R /. 2.0R);
  lemma_asin_unique b p (fun _ -> 0.0R) 1.0R (b.pi /. 2.0R);
  lemma_asin_unique b p (fun _ -> 0.0R) (1.0R /. 2.0R) (b.pi /. 6.0R);
  lemma_asin_odd b p (fun _ -> 0.0R) 1.0R;
  lemma_asin_odd b p (fun _ -> 0.0R) (1.0R /. 2.0R);
  lemma_atan_unique b p 1.0R (b.pi /. 4.0R);
  lemma_atan_odd b p 1.0R

let lemma_exp_inverse (b:analytic_basis) (x:real)
  : Lemma (exp b x >. 0.0R /\ exp b (0.0R -. x) >. 0.0R /\
           exp b x *. exp b (0.0R -. x) == 1.0R) =
  lemma_exp_positive b x;
  lemma_exp_positive b (0.0R -. x);
  lemma_exp_add b x (0.0R -. x);
  lemma_exp_zero b

let lemma_cosh_positive (b:analytic_basis) (x:real) =
  lemma_exp_positive b x;
  lemma_exp_positive b (0.0R -. x)

let lemma_hyperbolic_parity (b:analytic_basis) (q:C.quotient) (x:real) =
  lemma_cosh_positive b x;
  lemma_cosh_positive b (0.0R -. x);
  assert (sinh b (0.0R -. x) == 0.0R -. sinh b x /\ cosh b (0.0R -. x) == cosh b x);
  lemma_quotient_negate (sinh b x) (cosh b x)

#push-options "--using_facts_from 'Prims FStar.Real' --fuel 0 --ifuel 0"
let lemma_asinh_argument (x r:real)
  : Lemma (requires r >=. 0.0R /\ r *. r == 1.0R +. x *. x)
          (ensures x +. r >. 0.0R) = ()
let lemma_sinh_inverse_numbers (x r u v:real)
  : Lemma (requires u >. 0.0R /\ u *. v == 1.0R /\ u == x +. r /\
                    r *. r == 1.0R +. x *. x)
          (ensures (u -. v) /. 2.0R == x) = ()
let lemma_cosh_inverse_numbers (x r u v:real)
  : Lemma (requires u >. 0.0R /\ u *. v == 1.0R /\ u == x +. r /\
                    r *. r == x *. x -. 1.0R)
          (ensures (u +. v) /. 2.0R == x) = ()
let lemma_tanh_inverse_numbers (x u v:real)
  : Lemma (requires 0.0R -. 1.0R <. x /\ x <. 1.0R /\ u >. 0.0R /\
                    u *. v == 1.0R /\ u *. u == (1.0R +. x) /. (1.0R -. x))
          (ensures (u -. v) /. 2.0R == x *. ((u +. v) /. 2.0R)) = ()
let lemma_tanh_range_numbers (u v:real)
  : Lemma (requires u >. 0.0R /\ v >. 0.0R)
          (ensures 0.0R -. 1.0R <. ((u -. v) /. 2.0R) /. ((u +. v) /. 2.0R) /\
                   ((u -. v) /. 2.0R) /. ((u +. v) /. 2.0R) <. 1.0R) = ()
#pop-options

let lemma_tanh_range (b:analytic_basis) (q:C.quotient) (x:real) =
  lemma_exp_positive b x;
  lemma_exp_positive b (0.0R -. x);
  lemma_cosh_positive b x;
  lemma_tanh_range_numbers (exp b x) (exp b (0.0R -. x))

let lemma_sinh_asinh (b:analytic_basis) (x:real) =
  let r = S.sqrt (1.0R +. x *. x) in
  S.sqrt_square (1.0R +. x *. x);
  lemma_asinh_argument x r;
  let a = asinh b x in
  lemma_ln_positive b (fun _ -> 0.0R) (x +. r);
  lemma_exp_inverse b a;
  lemma_sinh_inverse_numbers x r (exp b a) (exp b (0.0R -. a))

let lemma_cosh_acosh (b:analytic_basis) (outside:real -> GTot real) (x:real{x >=. 1.0R}) =
  let r = S.sqrt (x *. x -. 1.0R) in
  S.sqrt_square (x *. x -. 1.0R);
  let a = acosh b outside x in
  lemma_ln_positive b (fun _ -> 0.0R) (x +. r);
  lemma_exp_inverse b a;
  lemma_cosh_inverse_numbers x r (exp b a) (exp b (0.0R -. a))

let lemma_tanh_atanh (b:analytic_basis) (q:C.quotient)
  (outside:real -> GTot real) (x:real{0.0R -. 1.0R <. x /\ x <. 1.0R}) =
  let r = (1.0R +. x) /. (1.0R -. x) in
  let a = atanh b outside x in
  lemma_ln_positive b (fun _ -> 0.0R) r;
  lemma_exp_add b a a;
  assert (a +. a == ln b (fun _ -> 0.0R) r);
  lemma_exp_inverse b a;
  lemma_cosh_positive b a;
  lemma_tanh_inverse_numbers x (exp b a) (exp b (0.0R -. a))

let lemma_hyperbolic_zero (b:analytic_basis) (q:C.quotient) (outside:real -> GTot real) =
  lemma_exp_zero b;
  S.sqrt_zero ();
  S.sqrt_one ();
  lemma_ln_one b (fun _ -> 0.0R)

let lemma_tan_pi_shift_compatible (b:analytic_basis) (q:C.quotient) (x:real) =
  if ID.strong_excluded_middle (cos b x == 0.0R) then (
    lemma_trig_circle b x;
    lemma_trig_pi_shift b x;
    if ID.strong_excluded_middle (sin b x == 1.0R) then () else (
      assert (sin b x == 0.0R -. 1.0R)))
  else lemma_tan_pi_shift b q x

let rec lemma_cos_nat_pi_zeros (b:analytic_basis) (x:real) (n:nat)
  : Lemma (ensures (cos b (x +. of_int n *. b.pi) == 0.0R <==> cos b x == 0.0R))
          (decreases n) =
  if n = 0 then () else (
    lemma_cos_nat_pi_zeros b x (n - 1);
    lemma_trig_pi_shift b (x +. of_int (n - 1) *. b.pi);
    assert (x +. of_int (n - 1) *. b.pi +. b.pi == x +. of_int n *. b.pi))

let rec lemma_tan_nat_pi_period (b:analytic_basis) (q:C.quotient) (x:real) (n:nat)
  : Lemma (requires ~(cos b x == 0.0R) \/ tangent_pole_compatible q)
          (ensures tan b q (x +. of_int n *. b.pi) == tan b q x)
          (decreases n) =
  if n = 0 then () else (
    lemma_tan_nat_pi_period b q x (n - 1);
    let y = x +. of_int (n - 1) *. b.pi in
    lemma_cos_nat_pi_zeros b x (n - 1);
    if ID.strong_excluded_middle (tangent_pole_compatible q)
    then lemma_tan_pi_shift_compatible b q y
    else lemma_tan_pi_shift b q y;
    assert (y +. b.pi == x +. of_int n *. b.pi))

let lemma_tan_integer_pi_period (b:analytic_basis) (q:C.quotient) (x:real) (k:int) =
  if k >= 0 then lemma_tan_nat_pi_period b q x k
  else (
    let y = x +. of_int k *. b.pi in
    lemma_cos_nat_pi_zeros b y (0 - k);
    assert (y +. of_int (0 - k) *. b.pi == x);
    lemma_tan_nat_pi_period b q y (0 - k))
