module Z3.Fp.Mpf.Semantics

(* ----------------------------------------------------------------- *)
(* Self-contained integer power-of-two helper (mirrors the pattern    *)
(* used throughout the seq/fpa audits).                               *)
(* ----------------------------------------------------------------- *)

let rec lemma_pow2_monotone (a b:nat)
  : Lemma (requires a < b) (ensures pow2 a < pow2 b)
          (decreases b)
  = if b - a = 1 then () else lemma_pow2_monotone a (b - 1)

(* ----------------------------------------------------------------- *)
(* Exponent landmarks, transcribed verbatim from mpf.cpp:1839-1866.   *)
(* `ebits` is the number of exponent bits (SASSERT'd >= 2 for bot/top, *)
(* >= 1 for min/max in the source; we require >= 2 throughout, which   *)
(* covers every real use since IEEE formats all have ebits >= 2).     *)
(* ----------------------------------------------------------------- *)

let lemma_bias_unbias_inverse (ebits:nat{ebits >= 2}) (u:int)
  : Lemma (unbias_exp ebits (bias_exp ebits u) = u)
  = ()

let lemma_unbias_bias_inverse (ebits:nat{ebits >= 2}) (b:int)
  : Lemma (bias_exp ebits (unbias_exp ebits b) = b)
  = ()

(* Theorem: the landmarks are strictly ordered, i.e. there is a        *)
(* nonempty "normal" range strictly between bot and top, consistent    *)
(* with mpf.cpp relying on `bot < min_exp <= max_exp < top` implicitly. *)
let lemma_exp_landmarks_ordered (ebits:nat{ebits >= 2})
  : Lemma (mk_bot_exp ebits < mk_min_exp ebits /\
           mk_min_exp ebits <= mk_max_exp ebits /\
           mk_max_exp ebits < mk_top_exp ebits)
  = ()  // pure linear arithmetic on the closed forms above.

(* ----------------------------------------------------------------- *)
(* Classification predicates, transcribed verbatim from                *)
(* mpf.cpp:389-391 (is_zero) and mpf.cpp:1781-1803                     *)
(* (is_nan/is_inf/is_normal/is_denormal). `sig` stands for the (always  *)
(* nonnegative) significand magnitude; `e` is the raw (unbiased, as     *)
(* stored in `mpf.exponent`) exponent field.                           *)
(* ----------------------------------------------------------------- *)

let lemma_classification_exhaustive_disjoint
    (ebits:nat{ebits >= 2}) (e:int{mk_bot_exp ebits <= e /\ e <= mk_top_exp ebits}) (sig:nat)
  : Lemma (ensures
      (* exhaustive: at least one holds *)
      (is_zero_p ebits e sig || is_denormal_p ebits e sig ||
       is_normal_p ebits e sig || is_nan_p ebits e sig || is_inf_p ebits e sig) /\
      (* pairwise disjoint *)
      (is_zero_p ebits e sig     ==> not (is_denormal_p ebits e sig || is_normal_p ebits e sig || is_nan_p ebits e sig || is_inf_p ebits e sig)) /\
      (is_denormal_p ebits e sig ==> not (is_zero_p ebits e sig || is_normal_p ebits e sig || is_nan_p ebits e sig || is_inf_p ebits e sig)) /\
      (is_normal_p ebits e sig   ==> not (is_zero_p ebits e sig || is_denormal_p ebits e sig || is_nan_p ebits e sig || is_inf_p ebits e sig)) /\
      (is_nan_p ebits e sig      ==> not (is_zero_p ebits e sig || is_denormal_p ebits e sig || is_normal_p ebits e sig || is_inf_p ebits e sig)) /\
      (is_inf_p ebits e sig      ==> not (is_zero_p ebits e sig || is_denormal_p ebits e sig || is_normal_p ebits e sig || is_nan_p ebits e sig)))
  = ()

(* ----------------------------------------------------------------- *)
(* Rational value semantics, transcribed verbatim from                 *)
(* `mpf_manager::to_rational` (mpf.cpp:1705-1719), applied to an        *)
(* already-`unpack`ed (normalize=true) representative: after unpack,    *)
(* a normal number's significand has the hidden bit added in, and a     *)
(* subnormal's significand/exponent have been shifted so that the       *)
(* significand occupies the full `sbits` width (mpf.cpp:1943-1955).     *)
(* In both cases the code computes                                      *)
(*                                                                      *)
(*     n = (+/-) significand,  d = 2^(sbits-1)                          *)
(*     value = n * 2^exponent / d     (if exponent >= 0)                *)
(*           = n / (d * 2^-exponent)  (if exponent <  0)                *)
(*                                                                      *)
(* which is the same closed-form value in both branches:                *)
(*     value = (-1)^sign * significand * 2^exponent / 2^(sbits-1)       *)
(*                                                                      *)
(* This is *exactly* the `val_of` ground truth introduced abstractly    *)
(* in theories/fp/Z3.Fp.RoundingBits.fst (`val_of cs e s = s * 2^e / 2^cs`, there     *)
(* with `cs = sbits - 1`) to reason about successor/predecessor gaps.   *)
(* We restate it here using a rational-number pair (num, den) to avoid  *)
(* a dependency on F*'s real numbers, matching the audit's established  *)
(* no-stdlib-reals style.                                               *)
(* ----------------------------------------------------------------- *)

let lemma_to_rational_matches_val_of
    (sign:bool) (sig:nat) (exponent:int) (sbits:pos{sbits >= 1})
  : Lemma (rat_eq (mpf_to_rational sign sig exponent sbits)
                  (val_of (sbits - 1) exponent (if sign then - sig else sig)))
  = ()

(* Sanity instance: zero significand always yields value 0, regardless  *)
(* of exponent or sign -- i.e. `is_zero_p`/`is_pzero`/`is_nzero`'s        *)
(* "value 0" reading is consistent with the general value formula.      *)
let lemma_zero_significand_value_zero
    (sign:bool) (exponent:int) (sbits:pos{sbits >= 1})
  : Lemma (rat_eq (mpf_to_rational sign 0 exponent sbits) ({ num = 0; den = 1 }))
  = ()
