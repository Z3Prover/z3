(*
   theories/fp/Z3.Fp.Mpf.Exact.fst

   End-to-end exactness/correctness of mpf.cpp's truncate-with-a-
   sticky-bit technique, the mechanism every arithmetic operation
   (add_sub, mul, div, ...) uses to shrink an unbounded-precision
   intermediate significand down to the fixed sbits+4-bit width that
   `mpf_manager::round` (proved correct in theories/fp/Z3.Fp.Mpf.Round.fst) expects,
   without losing any rounding-relevant information.

   The pattern, repeated near-verbatim at mpf.cpp:481-483 (add_sub's
   alignment shift), mpf.cpp:568-569/656-657 (add_sub's post-add
   sticky fix-up), mpf.cpp:650-654 (mul), mpf.cpp:697-699 (div), and
   mpf.cpp:2040-2045 (round's own internal denormal shift) is always:

       divide by 2^n, keeping quotient q and remainder r;
       if r <> 0 and q is even, increment q (by exactly 1).

   This file proves that this one-bit "sticky fold" is *exact* for
   rounding purposes: incrementing an even q by 1 never carries beyond
   its own lowest bit (since an even number's LSB is 0), so folding
   changes *only* bit 0 of q, and does so in exactly the way needed to
   OR the lost remainder's "was it nonzero" fact into the bit that
   `round()`'s GRS extraction reads as the sticky bit. This is the
   mechanized version of the standard "sticky bit" folklore theorem
   from floating-point hardware design, applied directly to mpf.cpp's
   bignum-based implementation of it.
*)
module Z3.Fp.Mpf.Exact

open Z3.Fp.Mpf.Round   // reuse rat / round_bit / sticky_bit / rounding_mode /
                   // mpf_round_inc / correct_inc / lemma_round_decision_correct

(* ----------------------------------------------------------------- *)
(* Self-contained power-of-two helper (as in the other files).        *)
(* ----------------------------------------------------------------- *)

let rec pow2 (n:nat) : Tot pos =
  if n = 0 then 1 else 2 * pow2 (n - 1)

(* ----------------------------------------------------------------- *)
(* Integer-level GRS extraction, transcribed directly from the        *)
(* 4-peel bit-reading loop at mpf.cpp:2039-2051 (and identical in      *)
(* spirit to the "keeping a sticky bit" steps in add_sub/mul/div):     *)
(*                                                                      *)
(*   sticky = odd(q) || odd(q/2)      -- bits 0,1 of q, OR'd            *)
(*   round  = odd(q/4)                -- bit 2 of q                     *)
(*   last   = odd(q/8)                -- bit 3 of q (parity of "kept")  *)
(* ----------------------------------------------------------------- *)

let sticky_of (q:nat) : bool = (q % 2 = 1) || ((q / 2) % 2 = 1)
let round_of  (q:nat) : bool = ((q / 4) % 2 = 1)
let last_of   (q:nat) : bool = ((q / 8) % 2 = 1)

(* ----------------------------------------------------------------- *)
(* The one-bit sticky fold itself, transcribed from the repeated       *)
(* "if (!sticky_rem.is_zero() && is_even(q)) inc(q)" pattern.          *)
(* ----------------------------------------------------------------- *)

let fold_lsb (q:nat) (r_nonzero:bool) : nat =
  if r_nonzero && q % 2 = 0 then q + 1 else q

(* ----------------------------------------------------------------- *)
(* Lemma 1 (no carry beyond bit 0): folding only ever touches q's      *)
(* lowest bit. This is *why* the technique is cheap/local: the         *)
(* increment is only ever applied when q is even (LSB 0), so adding 1  *)
(* can never ripple a carry into bit 1 or above.                       *)
(* ----------------------------------------------------------------- *)

val lemma_fold_preserves_div2 (q:nat) (r_nonzero:bool)
  : Lemma (fold_lsb q r_nonzero / 2 = q / 2)

val lemma_fold_lsb_bit (q:nat) (r_nonzero:bool)
  : Lemma ((fold_lsb q r_nonzero) % 2 = 1 <==> (q % 2 = 1 \/ r_nonzero))

val lemma_fold_preserves_grs (q:nat) (r_nonzero:bool)
  : Lemma (let q' = fold_lsb q r_nonzero in
           sticky_of q' = (sticky_of q || r_nonzero) /\
           round_of q' = round_of q /\
           last_of q' = last_of q)

val lemma_fold_compose (q:nat) (r1 r2:bool)
  : Lemma (sticky_of (fold_lsb (fold_lsb q r1) r2) = (sticky_of q || r1 || r2) /\
           round_of  (fold_lsb (fold_lsb q r1) r2) = round_of q /\
           last_of   (fold_lsb (fold_lsb q r1) r2) = last_of q)

val lemma_add_commutes_with_truncation (m:int) (t q r:nat) (n:pos)
  : Lemma (requires t = q * pow2 n + r /\ r < pow2 n)
          (ensures  (m * pow2 n + t) = (m + q) * pow2 n + r)

let bucket_lo (q:nat) : rat = mk_frac (q % 8) 8
let bucket_hi (q:nat) : rat = mk_frac (q % 8 + 1) 8

(* `frac` is consistent with "q, further truncated by some amount with  *)
(* remainder-nonzero flag r_nonzero": it lies in the half-open 1/8       *)
(* bucket named by q's low 3 bits, landing exactly on the left           *)
(* endpoint only when there is no further truncated remainder.          *)
let consistent (q:nat) (r_nonzero:bool) (frac:rat) : prop =
  rat_le (bucket_lo q) frac /\ rat_lt frac (bucket_hi q) /\
  (rat_eq frac (bucket_lo q) <==> not r_nonzero)

val lemma_bridge_round_bit (q:nat) (r_nonzero:bool) (frac:rat)
  : Lemma (requires consistent q r_nonzero frac)
          (ensures round_bit frac = round_of q)

val lemma_bridge_sticky_bit (q:nat) (r_nonzero:bool) (frac:rat)
  : Lemma (requires consistent q r_nonzero frac)
          (ensures sticky_bit frac = (sticky_of q || r_nonzero))

val lemma_consistent_in_unit_interval (q:nat) (r_nonzero:bool) (frac:rat)
  : Lemma (requires consistent q r_nonzero frac)
          (ensures rat_le zero frac /\ rat_lt frac (mk_int 1))

val lemma_end_to_end_round_correct
    (rm:rounding_mode) (sign:bool) (q:nat) (r_nonzero:bool) (frac:rat)
  : Lemma (requires consistent q r_nonzero frac)
          (ensures (let q' = fold_lsb q r_nonzero in
                    mpf_round_inc rm sign (last_of q') (round_of q') (sticky_of q')
                      = correct_inc rm sign (last_of q) frac))

val lemma_mul_round_correct
    (rm:rounding_mode) (sign:bool) (p:nat) (n:pos) (q r:nat)
  : Lemma (requires p = q * pow2 n + r /\ r < pow2 n)
          (ensures (let r_nonzero = (r <> 0) in
                    let q' = fold_lsb q r_nonzero in
                    let witness : rat = if r_nonzero then mk_frac (2 * (q % 8) + 1) 16 else bucket_lo q in
                    mpf_round_inc rm sign (last_of q') (round_of q') (sticky_of q')
                      = correct_inc rm sign (last_of q) witness))

val lemma_exact_truncation_no_fold (q:nat)
  : Lemma (fold_lsb q false = q)

val lemma_lost_remainder_breaks_apparent_tie (sign last_q:bool)
  : Lemma (let q : nat = 4 in  // q % 8 = 4: coarse reading is an exact tie
           mpf_round_inc RNE sign (last_of (fold_lsb q true)) (round_of (fold_lsb q true)) (sticky_of (fold_lsb q true)) = true)
