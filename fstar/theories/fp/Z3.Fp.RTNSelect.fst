module Z3.Fp.RTNSelect

(* The five IEEE-754 rounding modes, as distinguished by `bv_rm`'s
   3-bit encoding (BV_RM_TIES_TO_EVEN / BV_RM_TIES_TO_AWAY /
   BV_RM_TO_POSITIVE / BV_RM_TO_NEGATIVE / BV_RM_TO_ZERO). *)
let lemma_fixed_correct (#a:Type) (r:rm) (tn tz tp nta nte: a)
  : Lemma (select_fixed r tn tz tp nta nte == spec r tn tz tp nta nte)
  = ()

(* ----------------------------------------------------------------- *)
(* Theorem 2 (the bug, precisely located): `select_old` disagrees      *)
(* with `spec` *only* at RTN (all other four modes are handled by     *)
(* c2/c3/c4, which the bug never touched), and there it always        *)
(* returns `tz` instead of the correct `tn`.                          *)
(* ----------------------------------------------------------------- *)
let lemma_old_wrong_at_rtn (#a:Type) (tn tz tp nta nte: a)
  : Lemma (select_old RTN tn tz tp nta nte == tz /\
           spec RTN tn tz tp nta nte == tn)
  = ()

(* Corollary: whenever the RTN and RTZ precomputed results actually
   differ (the only case where the bug has observable consequences --
   e.g. any negative, inexactly-representable `q * 2^e`, as in PR
   #11159's regression test with `q * 2^e = -0.1`), the old chain's
   output is provably wrong. *)
let lemma_old_unsound_when_distinguishable (#a:Type) (tn tz tp nta nte: a)
  : Lemma (requires tn =!= tz)
          (ensures select_old RTN tn tz tp nta nte =!= spec RTN tn tz tp nta nte)
  = ()

(* ----------------------------------------------------------------- *)
(* Theorem 3 (no regression elsewhere): for the other four modes, the  *)
(* old and fixed chains coincide -- the fix is a strictly local         *)
(* correction, touching only the RTN case, consistent with the PR's     *)
(* one-line diff and its regression test leaving all other rounding     *)
(* modes' behavior unchanged.                                           *)
(* ----------------------------------------------------------------- *)
let lemma_agree_off_rtn (#a:Type) (r:rm) (tn tz tp nta nte: a)
  : Lemma (requires r <> RTN)
          (ensures select_old r tn tz tp nta nte == select_fixed r tn tz tp nta nte)
  = ()
