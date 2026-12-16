module Z3ArithTranscendentalsTests

open FStar.Real
module T = Z3ArithTranscendentals
module C = Z3.Complex
module ID = FStar.IndefiniteDescription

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

let tangent_pole_rejects_unconditional_pi_shift (b:T.analytic_basis)
  : Lemma (~(T.tan b (pole_sensitive_quotient ()) (b.T.pi /. 2.0R +. b.T.pi) ==
             T.tan b (pole_sensitive_quotient ()) (b.T.pi /. 2.0R))) =
  T.lemma_trig_half_pi b;
  T.lemma_trig_pi_shift b (b.T.pi /. 2.0R);
  assert ((pole_sensitive_quotient ()).C.apply 1.0R 0.0R == 1.0R);
  assert ((pole_sensitive_quotient ()).C.apply (0.0R -. 1.0R) 0.0R == 0.0R -. 1.0R)
