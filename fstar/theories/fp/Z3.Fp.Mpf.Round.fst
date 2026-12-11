module Z3.Fp.Mpf.Round

(* ----------------------------------------------------------------- *)
(* Self-contained rational numbers, as in theories/fp/Z3.Fp.RoundingAudit.fst.      *)
(* ----------------------------------------------------------------- *)

let lemma_round_decision_correct
    (rm:rounding_mode) (sign last:bool) (frac:rat{rat_le zero frac /\ rat_lt frac (mk_int 1)})
  : Lemma (ensures mpf_round_inc rm sign last (round_bit frac) (sticky_bit frac) = correct_inc rm sign last frac)
  =
  // Case split exactly mirrors the case split inside `correct_inc`,
  // so that `round_bit`/`sticky_bit` reduce to concrete booleans on
  // each branch and both sides of the equation become literal
  // boolean formulas that Z3 discharges directly.
  if rat_eq frac zero then ()
  else if rat_lt frac half then ()
  else if rat_eq frac half then ()
  else ()

(* ----------------------------------------------------------------- *)
(* Sanity corollaries: concrete instances pinning down the reading of   *)
(* each mode, so a future reader/reviewer can spot-check the theorem    *)
(* against familiar examples without re-deriving the case split.        *)
(* ----------------------------------------------------------------- *)

(* RNE: an exact tie (frac = 1/2) on an already-even kept value does    *)
(* NOT round up (stays at the even candidate). *)
let lemma_rne_tie_even_no_bump ()
  : Lemma (mpf_round_inc RNE false false (round_bit half) (sticky_bit half) = false)
  = ()

(* RNE: an exact tie on an odd kept value DOES round up (to make it     *)
(* even). *)
let lemma_rne_tie_odd_bumps ()
  : Lemma (mpf_round_inc RNE false true (round_bit half) (sticky_bit half) = true)
  = ()

(* RNA: an exact tie always rounds away from the kept value, regardless *)
(* of parity. *)
let lemma_rna_tie_always_bumps (last:bool)
  : Lemma (mpf_round_inc RNA false last (round_bit half) (sticky_bit half) = true)
  = ()

(* RTZ: never increments, for any sign/parity/fraction -- pure           *)
(* truncation. *)
let lemma_rtz_never_bumps (sign last:bool) (frac:rat{rat_le zero frac /\ rat_lt frac (mk_int 1)})
  : Lemma (mpf_round_inc RTZ sign last (round_bit frac) (sticky_bit frac) = false)
  = ()

(* RTP (toward +infinity): a positive number with any nonzero discarded *)
(* fraction rounds its magnitude up (ceiling); a negative number never   *)
(* does (truncating the magnitude moves the signed value toward +inf).  *)
let lemma_rtp_positive_any_discard_bumps (last:bool)
  : Lemma (mpf_round_inc RTP false last (round_bit half) (sticky_bit half) = true)
  = ()

let lemma_rtp_negative_never_bumps (last:bool) (frac:rat{rat_le zero frac /\ rat_lt frac (mk_int 1)})
  : Lemma (mpf_round_inc RTP true last (round_bit frac) (sticky_bit frac) = false)
  = ()
