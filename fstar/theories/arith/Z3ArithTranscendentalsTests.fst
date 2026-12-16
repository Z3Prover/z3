module Z3ArithTranscendentalsTests

open FStar.Real
module T = Z3ArithTranscendentals
module C = Z3.Complex
module ID = FStar.IndefiniteDescription
module S = FStar.Math.Sqrt

#set-options "--fuel 1 --ifuel 0 --z3rlimit 10 --smtencoding.elim_box true --smtencoding.nl_arith_repr native"

let inverse_and_shift (b:T.analytic_basis) (outside:real -> GTot real) (x:real)
  : Lemma (T.ln b outside (T.exp b (x +. b.pi)) == x +. b.pi /\
           T.sin b (x -. b.pi /. 2.0R) == 0.0R -. T.cos b x /\
           T.cos b (x -. b.pi /. 2.0R) == T.sin b x) =
  T.lemma_ln_exp b outside (x +. b.pi);
  let y = x -. b.pi /. 2.0R in
  assert (y +. b.pi /. 2.0R == x);
  T.lemma_trig_phase b y

let preserve_nonpositive_log (b:T.analytic_basis)
  : Lemma (T.ln b (fun _ -> 7.0R) (0.0R -. 1.0R) == 7.0R /\
           T.ln b (fun _ -> 9.0R) 0.0R == 9.0R) =
  T.lemma_ln_outside b (fun _ -> 7.0R) (0.0R -. 1.0R);
  T.lemma_ln_outside b (fun _ -> 9.0R) 0.0R

let pole_sensitive_quotient () : GTot C.quotient =
  { C.apply = fun x y ->
      if ID.strong_excluded_middle (y == 0.0R) then x else x /. y }

let constant_pole_quotient () : GTot C.quotient =
  { C.apply = fun x y ->
      if ID.strong_excluded_middle (y == 0.0R) then 7.0R else x /. y }

let tangent_pole_rejects_unconditional_pi_shift (b:T.analytic_basis)
  : Lemma (~(T.tan b (pole_sensitive_quotient ()) (b.T.pi /. 2.0R +. b.T.pi) ==
             T.tan b (pole_sensitive_quotient ()) (b.T.pi /. 2.0R))) =
  T.lemma_trig_half_pi b;
  T.lemma_trig_pi_shift b (b.T.pi /. 2.0R);
  assert ((pole_sensitive_quotient ()).C.apply 1.0R 0.0R == 1.0R);
  assert ((pole_sensitive_quotient ()).C.apply (0.0R -. 1.0R) 0.0R == 0.0R -. 1.0R)

let inverse_boundaries_and_negative_inputs (b:T.analytic_basis) (p:T.principal_basis b)
  : Lemma (T.asin b p (fun _ -> 7.0R) 2.0R == 7.0R /\
           T.asin b p (fun _ -> 7.0R) (0.0R -. 2.0R) == 0.0R -. 7.0R /\
           T.acos b p (fun _ -> 9.0R) 2.0R == 9.0R /\
           T.acos b p (fun _ -> 9.0R) (0.0R -. 2.0R) == 9.0R /\
           T.asin b p (fun _ -> 7.0R) 1.0R == b.T.pi /. 2.0R /\
           T.asin b p (fun _ -> 7.0R) (0.0R -. 1.0R) == 0.0R -. b.T.pi /. 2.0R /\
           T.atan b p (0.0R -. 2.0R) == 0.0R -. T.atan b p 2.0R) =
  T.lemma_inverse_trig_special b p (fun _ -> 7.0R);
  T.lemma_atan_odd b p 2.0R

let principal_inverse_compositions (b:T.analytic_basis) (p:T.principal_basis b) (q:C.quotient)
  : Lemma (T.sin b (T.acos b p (fun _ -> 7.0R) 1.0R) == 0.0R /\
           T.sin b (T.acos b p (fun _ -> 7.0R) (0.0R -. 1.0R)) == 0.0R /\
           T.sin b (T.acos b p (fun _ -> 7.0R) 0.0R) == 1.0R /\
           T.sin b (T.asin b p (fun _ -> 7.0R) (1.0R /. 2.0R)) == 1.0R /. 2.0R /\
           T.cos b (T.acos b p (fun _ -> 7.0R) (0.0R -. 1.0R /. 2.0R)) ==
             0.0R -. 1.0R /. 2.0R /\
           T.tan b q (T.atan b p (0.0R -. 2.0R)) == 0.0R -. 2.0R) =
  T.lemma_sin_acos b p (fun _ -> 7.0R) 1.0R;
  T.lemma_sin_acos b p (fun _ -> 7.0R) (0.0R -. 1.0R);
  T.lemma_sin_acos b p (fun _ -> 7.0R) 0.0R;
  S.sqrt_zero ();
  S.sqrt_one ();
  T.lemma_inverse_trig_compositions b p (fun _ -> 7.0R) (1.0R /. 2.0R);
  T.lemma_inverse_trig_compositions b p (fun _ -> 7.0R) (0.0R -. 1.0R /. 2.0R);
  T.lemma_tan_atan b p q (0.0R -. 2.0R)

let exact_angles_across_quadrants (b:T.analytic_basis) (q:C.quotient)
  : Lemma (T.sin b (19.0R *. b.T.pi /. 12.0R) ==
             0.0R -. (S.sqrt 6.0R +. S.sqrt 2.0R) /. 4.0R /\
           T.cos b (23.0R *. b.T.pi /. 12.0R) ==
             (S.sqrt 6.0R +. S.sqrt 2.0R) /. 4.0R /\
           T.tan b q (b.T.pi /. 4.0R) == 1.0R /\
           T.sin b (0.0R -. b.T.pi /. 6.0R) == 0.0R -. 1.0R /. 2.0R) =
  T.lemma_twelfth_values b 19;
  T.lemma_twelfth_values b 23;
  assert_norm (T.twelfth_values 19 ==
    (0.0R -. (S.sqrt 6.0R +. S.sqrt 2.0R) /. 4.0R,
     0.0R -. (0.0R -. (S.sqrt 6.0R -. S.sqrt 2.0R) /. 4.0R)));
  assert_norm (T.twelfth_values 23 ==
    (0.0R -. (S.sqrt 6.0R -. S.sqrt 2.0R) /. 4.0R,
     0.0R -. (0.0R -. (S.sqrt 6.0R +. S.sqrt 2.0R) /. 4.0R)));
  T.lemma_exact_quarters b;
  S.sqrt_positive (1.0R /. 2.0R);
  T.lemma_exact_tangent b q (b.T.pi /. 4.0R)
    (S.sqrt (1.0R /. 2.0R)) (S.sqrt (1.0R /. 2.0R));
  assert_norm (T.twelfth_values 3 ==
    (S.sqrt (1.0R /. 2.0R), S.sqrt (1.0R /. 2.0R)));
  T.lemma_tan_twelfth_values b q 3;
  T.lemma_exact_sixths b;
  T.lemma_trig_negative b (b.T.pi /. 6.0R)

let hyperbolic_domains_are_not_extended (b:T.analytic_basis) (q:C.quotient)
  : Lemma (T.acosh b (fun _ -> 7.0R) 0.0R == 7.0R /\
           T.atanh b (fun _ -> 9.0R) 1.0R == 9.0R /\
           T.atanh b (fun _ -> 9.0R) (0.0R -. 1.0R) == 9.0R /\
           ~(T.cosh b (T.acosh b (fun _ -> 7.0R) 0.0R) == 0.0R) /\
           ~(T.tanh b q (T.atanh b (fun _ -> 9.0R) 1.0R) == 1.0R)) =
  T.lemma_cosh_positive b (T.acosh b (fun _ -> 7.0R) 0.0R);
  T.lemma_tanh_range b q (T.atanh b (fun _ -> 9.0R) 1.0R)

let hyperbolic_inverses_and_zero (b:T.analytic_basis) (q:C.quotient) (x:real)
  : Lemma (T.sinh b (T.asinh b x) == x /\
           T.cosh b (T.acosh b (fun _ -> 7.0R) 1.0R) == 1.0R /\
           T.tanh b q (T.atanh b (fun _ -> 9.0R) (1.0R /. 2.0R)) == 1.0R /. 2.0R /\
           T.asinh b 0.0R == 0.0R /\ T.acosh b (fun _ -> 7.0R) 1.0R == 0.0R /\
           T.atanh b (fun _ -> 9.0R) 0.0R == 0.0R) =
  T.lemma_sinh_asinh b x;
  T.lemma_cosh_acosh b (fun _ -> 7.0R) 1.0R;
  T.lemma_tanh_atanh b q (fun _ -> 9.0R) (1.0R /. 2.0R);
  T.lemma_hyperbolic_zero b q (fun _ -> 7.0R);
  T.lemma_hyperbolic_zero b q (fun _ -> 9.0R)

let integer_offsets_and_optional_pole_convention (b:T.analytic_basis) (q:C.quotient) (k:int)
  : Lemma (T.tan b q (b.T.pi /. 4.0R +. of_int k *. b.T.pi) == 1.0R /\
           T.tan b (constant_pole_quotient ())
             (b.T.pi /. 2.0R +. of_int k *. b.T.pi) == 7.0R /\
           ~(T.tangent_pole_compatible (pole_sensitive_quotient ()))) =
  T.lemma_exact_quarters b;
  S.sqrt_positive (1.0R /. 2.0R);
  T.lemma_tan_integer_pi_period b q (b.T.pi /. 4.0R) k;
  T.lemma_exact_tangent b q (b.T.pi /. 4.0R)
    (S.sqrt (1.0R /. 2.0R)) (S.sqrt (1.0R /. 2.0R));
  let constant_pole = constant_pole_quotient () in
  assert (constant_pole.C.apply 1.0R 0.0R == 7.0R);
  assert (constant_pole.C.apply (0.0R -. 1.0R) 0.0R == 7.0R);
  assert (T.tangent_pole_compatible constant_pole);
  T.lemma_trig_half_pi b;
  T.lemma_tan_integer_pi_period b constant_pole (b.T.pi /. 2.0R) k;
  assert ((pole_sensitive_quotient ()).C.apply 1.0R 0.0R == 1.0R);
  assert ((pole_sensitive_quotient ()).C.apply (0.0R -. 1.0R) 0.0R == 0.0R -. 1.0R)
