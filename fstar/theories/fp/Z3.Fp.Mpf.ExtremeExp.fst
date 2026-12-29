module Z3.Fp.Mpf.ExtremeExp

(* ----------------------------------------------------------------- *)
(* Bug A: the overflow check.                                         *)
(*                                                                      *)
(* `is_int64_repr` abstracts `mpz_manager::is_int64`: true iff the      *)
(* (unbounded) value fits the concrete int64 range. We use the actual   *)
(* int64 bounds so the "overflow is invisible to the old check"        *)
(* witness below is a literal, not merely a schematic, counterexample.  *)
(* ----------------------------------------------------------------- *)
let lemma_new_overflow_generalizes (max_exp e:int)
  : Lemma (requires old_overflow max_exp e)
          (ensures new_overflow max_exp e)
  = ()

(* Theorem A2 (the bug, precisely located): there exist genuinely
   overflowing exponents (e > max_exp, in fact arbitrarily large ones)
   that the old check fails to catch, because they exceed the int64
   range. Witness: e = 2^64 (one of PR #11160's literal regression-test
   exponent strings, "18446744073709551616"), with any realistic
   `max_exp` (e.g. 1023, binary64's). The new check correctly flags it. *)
let lemma_old_overflow_misses_huge_exponent ()
  : Lemma (let max_exp = 1023 in
           let e = 18446744073709551616 in  (* 2^64 *)
           e > max_exp /\
           ~(old_overflow max_exp e) /\
           new_overflow max_exp e)
  = ()

(* Same witness, the PR's other literal boundary case just above
   int64_max: e = 2^63 = int64_max + 1 ("9223372036854775808"). *)
let lemma_old_overflow_misses_int64_max_plus_one ()
  : Lemma (let max_exp = 1023 in
           let e = 9223372036854775808 in  (* 2^63 *)
           e > max_exp /\
           ~(old_overflow max_exp e) /\
           new_overflow max_exp e)
  = ()

(* ----------------------------------------------------------------- *)
(* Bug B: the underflow path, modeled via `round()`'s own, *exact*      *)
(* shift-distance computation (mpf.cpp 1985-2008), not a black box.    *)
(*                                                                      *)
(* Restricting to the "denormal/TINY" branch relevant here (beta <     *)
(* e_min, which always holds once the raw exponent is sufficiently     *)
(* negative, since beta == exponent - lz + 1 for an `lz` bounded        *)
(* independent of `exponent`): `sigma = exponent - e_min`, then capped   *)
(* below at `sigma_cap = -(sbits+2)`.                                   *)
(* ----------------------------------------------------------------- *)
let lemma_sigma_saturates (e_min sbits exponent:int)
  : Lemma (requires exponent <= e_min - sbits - 4)
          (ensures capped_sigma e_min sbits exponent == sigma_cap sbits)
  = ()

(* Theorem B2 (soundness of clamping): consequently, for *any* two
   exponents both at or below the floor, `capped_sigma` -- and hence,
   since `round()`'s entire subsequent computation (right-shift amount,
   sticky bit, final stored exponent `e_min`) is a function of
   `capped_sigma` alone in this branch -- the two calls to `round()`
   are computing on identical inputs and so produce identical results.
   In particular, clamping any such `exponent` up to the floor itself
   (as the fix does, `o.exponent = exp < exp_bound ? min_exp : ...`)
   changes nothing observable. *)
let lemma_clamp_is_transparent (e_min sbits min_exp exponent:int)
  : Lemma (requires min_exp == e_min - sbits - 4 /\
                    exponent <= min_exp)
          (ensures capped_sigma e_min sbits exponent == capped_sigma e_min sbits min_exp)
  =
  lemma_sigma_saturates e_min sbits exponent;
  lemma_sigma_saturates e_min sbits min_exp

(* Theorem B3 (the bug, precisely located): the old code's `else`
   branch reports infinity for *every* non-"small" exponent, including
   deep-underflow ones that are nowhere near overflowing -- e.g.
   `exponent = -(2^64)`, with `e_min = -1022` (binary64), `sbits = 53`:
   this is far below the floor (so by B1/B2 it should round to zero or
   the smallest subnormal, matching `mk_min_exp(ebits) - sbits - 4`'s
   derivation), yet the old code's `mk_inf` fallback would report
   infinity -- the opposite of underflow-to-zero. We witness this as:
   the exponent is (a) at/below the saturation floor (so its true
   rounded result only depends on `sigma_cap`, a *finite*, small
   negative shift -- not infinity), while (b) "not small" in the old
   code's sense is exactly the condition (`is_int64_repr` failing for
   magnitudes beyond int64) that PR #11160's own test exponent
   "-18446744073709551616" exercises. *)
let lemma_deep_underflow_is_not_overflow ()
  : Lemma (let e_min = -1022 in let sbits = 53 in
           let exponent = -18446744073709551616 in  (* -(2^64) *)
           exponent <= e_min - sbits - 4 /\
           ~(is_int64_repr exponent) /\
           capped_sigma e_min sbits exponent == sigma_cap sbits)
  = ()
