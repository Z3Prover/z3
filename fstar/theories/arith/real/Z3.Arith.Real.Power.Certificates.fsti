module Z3.Arith.Real.Power.Certificates

open FStar.Real
module R = Z3.Arith.Real.Power

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10 --smtencoding.nl_arith_repr native"

(* A certificate is a predicate on the exponent, not an equality with an
   algebraic numeral. This separates soundness from representability in a
   particular arithmetic backend. Rational coefficients/endpoints suffice.
   The backend must still support the polynomial constraint itself.

   Validity must hold for EVERY value satisfying the guard. Merely knowing
   that the current model's exponent is irrational is not sufficient. *)
let valid_zero_certificate (c:R.classifier) (guard:real -> prop) : prop =
  forall (y:real). guard y ==> R.outside_negative_domain c y

val certified_domain_guard (c:R.classifier) (guard:real -> prop)
    (x y:real)
  : Lemma (requires valid_zero_certificate c guard)
          (ensures x <. zero /\ guard y ==> R.power c x y == zero)

val certified_refinement (c:R.classifier) (guard:real -> prop)
    (x y p:real)
  : Lemma (requires valid_zero_certificate c guard /\
                    (x <. zero /\ guard y ==> p == zero))
          (ensures x <. zero /\ guard y ==> p == R.power c x y)

let rec polynomial (coefficients:list int) (y:real)
  : Tot real (decreases coefficients) =
  match coefficients with
  | [] -> zero
  | a::rest -> of_int a +. y *. polynomial rest y

let isolated_polynomial_guard (coefficients:list int)
    (lower upper y:real) : prop =
  polynomial coefficients y == zero /\ lower <. y /\ y <. upper

(* This is an explicit proof obligation, NOT an axiom or a supplied
   irreducibility/rational-root checker. It may be established separately
   by a rational-root theorem, or by a checked algebraic certificate.
   Root uniqueness is unnecessary for this zero-domain implication: all
   roots in the selected interval must be irrational. *)
let excludes_rationals (guard:real -> prop) : prop =
  forall (r:R.fraction). ~(guard (R.value r))

val certified_irrational (c:R.classifier) (guard:real -> prop) (y:real)
  : Lemma (requires excludes_rationals guard /\ guard y)
          (ensures c y == R.Irrational)

val irrational_certificate_valid (c:R.classifier) (guard:real -> prop)
  : Lemma (requires excludes_rationals guard)
          (ensures valid_zero_certificate c guard)

val polynomial_domain_guard (c:R.classifier) (coefficients:list int)
    (lower upper x y:real)
  : Lemma (requires excludes_rationals
             (isolated_polynomial_guard coefficients lower upper))
          (ensures
            x <. zero /\
            isolated_polynomial_guard coefficients lower upper y
            ==> R.power c x y == zero)

val polynomial_mismatch_excluded (c:R.classifier) (coefficients:list int)
    (lower upper:real) (x:real{x <. zero}) (y candidate:real)
  : Lemma (requires
             excludes_rationals
               (isolated_polynomial_guard coefficients lower upper) /\
             isolated_polynomial_guard coefficients lower upper y /\
             candidate =!= zero)
          (ensures candidate =!= R.power c x y)
