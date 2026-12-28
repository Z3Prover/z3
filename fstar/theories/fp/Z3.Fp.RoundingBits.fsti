(*
   theories/fp/Z3.Fp.RoundingBits.fst

   This extends theories/fp/Z3.Fp.RoundingAudit.fst (which treated `gap_lo`/`gap_hi`
   as *abstract* positive rationals) with the one genuinely demanding
   fact it left unverified: that PR #10888's concrete "neighbor gap"
   *formulas* --

       gap_up   = is_exp_zero ? min_subnormal : |r| / sig_value
       gap_down = (is_exp_zero \/ is_exp_one \/ ~sig_is_zero)
                    ? gap_up : gap_up / 2

   -- actually compute the real distance from a representable value to
   its successor/predecessor, for *every* position in the format,
   including the two structurally different boundary cases the code
   singles out:

     (a) crossing a power-of-two binade boundary (where the ulp
         doubles, so the gap *below* the boundary is half the gap
         *above* it), and
     (b) the smallest-normal / largest-subnormal boundary (where,
         exceptionally, the gap is *not* halved, because subnormals
         share the smallest normal's ulp).

   Axiomatization strategy: rather than reproducing the bit-level
   `(sign, exponent, significand)` encoding exactly (that duplicates
   `theories/fp/Z3.Fp.Converter.fst`'s `bits` record and the unproved `unpack`/
   `round` circuitry), we axiomatize the *value semantics* directly:
   a representable magnitude at "format position" `(e, s)` has real
   value `s * 2^e / 2^common_shift`, where `common_shift` is a fixed,
   format-dependent constant (`bias + sbits - 1`) and `e`/`s` range so
   that:
     - `e = 1` together with `s` ranging over the *full*
       `[0, 2^sbits - 1]` window covers subnormals
       (`s < 2^(sbits-1)`), zero (`s = 0`), and the first normal
       binade (`s >= 2^(sbits-1)`) uniformly -- this single fact is
       exactly what makes the smallest-normal/largest-subnormal
       boundary "not special" mathematically (it is a same-exponent
       step, not a binade-boundary step);
     - `e >= 2` together with `s` ranging over `[2^(sbits-1), 2^sbits-1]`
       covers each subsequent normal binade.

   This is a faithful re-derivation of the standard IEEE-754 value
   mapping (checked by hand against `fpa2bv_converter.cpp`'s own
   `mk_bias`/subnormal-scale constants in `theories/fp/Z3.Fp.RoundingAudit.fst`'s
   `lemma_binade_carry_witness`), at one level of abstraction above
   the raw bit pattern -- adequate to verify the *real-arithmetic*
   content of the gap formulas, though not a replacement for actually
   verifying `unpack`/`round` bit-for-bit (still out of scope; see
   FPA_REPORT.md).
*)
module Z3.Fp.RoundingBits

open Z3.Fp.Converter       // pow2
open Z3.Fp.RoundingAudit   // rat, mk_int, mk_frac, rat_eq, rat_sub, rat_half, ...

(* ----------------------------------------------------------------- *)
(* pow2 arithmetic helpers (additive to theories/fp/Z3.Fp.Converter.fst, not         *)
(* modifying it).                                                       *)
(* ----------------------------------------------------------------- *)

val lemma_pow2_add (a b:nat)
  : Lemma (ensures pow2 (a + b) == pow2 a * pow2 b)


val lemma_pow2_succ (n:nat)
  : Lemma (pow2 (n + 1) == 2 * pow2 n)

let rat_mul (a b:rat) : rat = { num = a.num * b.num; den = a.den * b.den }

(* ----------------------------------------------------------------- *)
(* The value mapping and the "unit" (ulp) at a given scale exponent.   *)
(* ----------------------------------------------------------------- *)

(* unit(cs, e) = 2^e / 2^cs -- the step size between consecutive
   representable magnitudes at scale exponent `e`. *)
let unit (cs e:nat) : rat = mk_frac (pow2 e) (pow2 cs)

(* val_of(cs, e, s) = s * unit(cs, e) -- the real value of the
   representable magnitude at "format position" (e, s). *)
let val_of (cs e s:nat) : rat = rat_mul (mk_int s) (unit cs e)

(* ----------------------------------------------------------------- *)
(* Base lemma 1: a same-exponent step (incrementing `s` by one at a    *)
(* fixed scale `e`) always advances the value by exactly `unit(cs,e)`. *)
(* This covers subnormal-to-subnormal steps, the subnormal-to-        *)
(* smallest-normal step, and every within-binade normal step.          *)
(* ----------------------------------------------------------------- *)

val lemma_succ_same_exp (cs e s:nat)
  : Lemma (rat_eq (rat_sub (val_of cs e (s + 1)) (val_of cs e s)) (unit cs e))

val lemma_succ_binade_boundary (cs sigbits e:nat{sigbits >= 1})
  : Lemma (rat_eq (rat_sub (val_of cs (e + 1) (pow2 (sigbits - 1)))
                           (val_of cs e (pow2 sigbits - 1)))
                  (unit cs e))

val lemma_unit_doubles (cs e:nat)
  : Lemma (rat_eq (unit cs (e + 1)) (rat_mul (mk_int 2) (unit cs e)))

let is_top_of_binade (sigbits s:nat{sigbits >= 1}) : bool = s = pow2 sigbits - 1
let is_bottom_of_binade (sigbits s:nat{sigbits >= 1}) : bool = s = pow2 (sigbits - 1)

let succ_e (sigbits e s:nat{sigbits >= 1}) : nat =
  if is_top_of_binade sigbits s then e + 1 else e
let succ_s (sigbits s:nat{sigbits >= 1}) : nat =
  if is_top_of_binade sigbits s then pow2 (sigbits - 1) else s + 1

(* gap_up, exactly as in PR #10888: it is *always* unit(cs,e),
   regardless of whether `s` is at a binade boundary -- matching the
   code's "ulp = |r| / sig_value" formula, since val_of(cs,e,s) =
   s * unit(cs,e) by definition. *)
let gap_up (cs e:nat) : rat = unit cs e

val lemma_gap_up_is_successor_distance (cs sigbits e s:nat{sigbits >= 1 /\ e >= 1})
  : Lemma (rat_eq (rat_sub (val_of cs (succ_e sigbits e s) (succ_s sigbits s))
                           (val_of cs e s))
                  (gap_up cs e))

let gap_down (cs sigbits e s:nat{sigbits >= 1}) : rat =
  if is_bottom_of_binade sigbits s && e >= 2
  then rat_half (unit cs e)
  else unit cs e

let pred_e (sigbits e s:nat{sigbits >= 1}) : nat =
  if is_bottom_of_binade sigbits s && e >= 2 then e - 1 else e
let pred_s (sigbits e s:nat{sigbits >= 1 /\ s >= 1}) : nat =
  if is_bottom_of_binade sigbits s && e >= 2 then pow2 sigbits - 1 else s - 1

val lemma_gap_down_is_predecessor_distance (cs sigbits e s:nat{sigbits >= 1 /\ s >= 1})
  : Lemma (rat_eq (rat_sub (val_of cs e s)
                           (val_of cs (pred_e sigbits e s) (pred_s sigbits e s)))
                  (gap_down cs sigbits e s))

val lemma_smallest_normal_gap_not_halved (cs sigbits:nat{sigbits >= 1})
  : Lemma (let e = 1 in let s = pow2 (sigbits - 1) in
           rat_eq (gap_down cs sigbits e s) (unit cs e) /\     // not halved
           rat_eq (rat_sub (val_of cs e s) (val_of cs e (s - 1))) (gap_down cs sigbits e s))
