module Z3.Fp.Mpf.RoundToIntegral

open Z3.Fp.Mpf.Semantics    // pow2, mk_bot_exp, mk_min_exp
open Z3.Fp.Mpf.Round      // rat, rat_eq/rat_lt/rat_le, rounding_mode, correct_inc

(* ----------------------------------------------------------------- *)
(* A dyadic rational `num * 2^e` (`num:nat`, `e:int` arbitrary), kept  *)
(* as an exact `rat` via a case split on the sign of `e` (needed only  *)
(* to keep the denominator a `pos`); and the key algebraic fact this   *)
(* whole proof rests on: scaling `num` up by `2^s` and `e` down by the *)
(* same `s` represents the same value (this is *exactly* what          *)
(* `renormalize()`'s left-shift-and-decrement-exponent loop does).      *)
(* ----------------------------------------------------------------- *)

let rec lemma_pow2_add (a b:nat)
  : Lemma (ensures pow2 (a + b) == pow2 a * pow2 b)
  = if a = 0 then () else lemma_pow2_add (a - 1) b

let lemma_rat_from_pow2_scale (num:nat) (e:int) (s:nat)
  : Lemma (rat_eq (rat_from_pow2 num e) (rat_from_pow2 (num * pow2 s) (e - s)))
  =
  if e >= 0 && e - s >= 0 then
    lemma_pow2_add s (e - s)                 // pow2 e = pow2 s * pow2 (e-s)
  else if e >= 0 (* e - s < 0 *) then
    lemma_pow2_add e (s - e)                 // pow2 s = pow2 e * pow2 (s-e)
  else if e - s >= 0 then
    ()                                       // vacuous: e<0, s:nat, e-s>=0 is contradictory
  else
    lemma_pow2_add s (- e)                   // pow2 (s-e) = pow2 s * pow2 (-e)

(* ----------------------------------------------------------------- *)
(* A denormal's raw stored fraction (sbits-1 bits) and its exact       *)
(* rational value, transcribed from `mpf_manager::to_rational`'s        *)
(* denormal branch (mpf.cpp ~1705-1719): value = frac / 2^(sbits-1) *   *)
(* 2^(min_exp) = frac * 2^(min_exp - (sbits-1)).                        *)
(* ----------------------------------------------------------------- *)

let lemma_pow2_monotone_le (a b:nat{a <= b})
  : Lemma (ensures pow2 a <= pow2 b)
  = if a = b then () else Z3.Fp.Mpf.Semantics.lemma_pow2_monotone a b

(* Every denormal of every format (`ebits >= 2`) genuinely has
   magnitude in `[0,1)`: `mk_min_exp ebits <= 0` always (it is `0`
   exactly for `ebits = 2`, strictly negative otherwise), so the
   exponent `e` below is always `<= -(sbits-1) < 0`, and `frac <
   2^(sbits-1) <= 2^(-e)` (monotonicity) gives `frac / 2^(-e) < 1`
   directly. This is proved *generally* (not just for `ebits >= 3`),
   so `denormal_value`'s result type can carry the refinement
   `correct_round_up` needs at every call site, instead of re-deriving
   it ad hoc per lemma. *)
let lemma_denormal_value_range
    (ebits sbits:nat{ebits >= 2 /\ sbits >= 2}) (frac:nat{frac < pow2 (sbits - 1)})
  : Lemma (
      let e = mk_min_exp ebits - (sbits - 1) in
      rat_le zero (rat_from_pow2 frac e) /\ rat_lt (rat_from_pow2 frac e) (mk_int 1)
    )
  =
  let me = mk_min_exp ebits in
  let e = me - (sbits - 1) in
  assert (e < 0);
  assert (sbits - 1 <= - e);
  lemma_pow2_monotone_le (sbits - 1) (- e)
  // `pow2 (sbits-1) <= pow2 (-e)`, combined with `frac < pow2
  // (sbits-1)`, gives `frac < pow2 (-e)`, i.e. (since `e < 0`,
  // `rat_from_pow2 frac e = mk_frac frac (pow2 (-e))`) exactly
  // `rat_lt (rat_from_pow2 frac e) (mk_int 1)`.

let lemma_old_decision_wrong_11139 ()
  : Lemma (
      let v = denormal_value 2 3 1 in           // 1/4, as in the issue
      rat_eq v (mk_frac 1 4) /\
      stored_round_up 2 3 NTE 1 <> correct_round_up NTE v /\   // old: true, correct: false
      stored_round_up 2 3 NTA 1 <> correct_round_up NTA v      // old: true, correct: false
    )
  =
  ()

(* A second, sharper witness: the OLD code also mishandles the actual
   *tie* case (frac = 2, true value exactly 1/2) under RNE, because its
   tie test additionally requires `frac = 0` (valid for normals, where
   an all-zero fraction with exponent -1 is the *only* way to represent
   exactly 1/2) -- for this denormal format, `frac = 2` is the one that
   is exactly 1/2, not `frac = 0`. *)
let lemma_old_decision_wrong_on_true_tie ()
  : Lemma (
      let v = denormal_value 2 3 2 in
      rat_eq v (mk_frac 1 2) /\
      stored_round_up 2 3 NTE 2 <> correct_round_up NTE v      // old: true (not recognized as tie), correct: false (tie-to-even)
    )
  = ()

(* ===================================================================
   Theorem 2 (scope explanation): the OLD decision is nonetheless
   ALWAYS correct once `ebits >= 3`, because then `mk_bot_exp ebits <=
   -2`, so every denormal of that format has stored_below_half = true,
   and every denormal's true value genuinely is < 1/2 -- matching the
   issue's own report that float16/32/64/128 are unaffected.
   =================================================================== *)

let lemma_bot_exp_small_when_ebits_ge_3 (ebits:nat{ebits >= 3})
  : Lemma (mk_bot_exp ebits <= -2)
  = Z3.Fp.Mpf.Semantics.lemma_pow2_monotone 1 (ebits - 1)   // pow2 1 < pow2 (ebits-1), i.e. 2 < pow2(ebits-1), so bot_exp <= -2

let lemma_denormal_lt_half_when_ebits_ge_3
    (ebits sbits:nat{ebits >= 3 /\ sbits >= 2}) (frac:nat{frac < pow2 (sbits - 1)})
  : Lemma (rat_lt (denormal_value ebits sbits frac) half)
  =
  lemma_bot_exp_small_when_ebits_ge_3 ebits;
  let me = mk_min_exp ebits in
  let e = me - (sbits - 1) in
  // `me <= -1` (just proved), `sbits - 1 >= 1`, so `e <= -2 < 0`; and
  // `-e >= sbits` since `-e = (sbits-1) - me >= (sbits-1) + 1 = sbits`.
  assert (e < 0);
  assert (sbits <= - e);
  lemma_pow2_monotone_le sbits (- e)
  // `pow2 sbits <= pow2 (-e)`; combined with `frac < pow2 (sbits-1)`
  // (so `frac * 2 < pow2 sbits`) and `denormal_value ebits sbits frac
  // = rat_from_pow2 frac e = mk_frac frac (pow2 (-e))` (since `e < 0`),
  // `rat_lt (mk_frac frac (pow2 (-e))) half` unfolds to exactly
  // `frac * 2 < pow2 (-e)`, which Z3 now closes directly.

let lemma_old_decision_correct_for_ebits_ge_3
    (ebits sbits:nat{ebits >= 3 /\ sbits >= 2}) (m:nearest_mode) (frac:nat{frac < pow2 (sbits - 1)})
  : Lemma (stored_round_up ebits sbits m frac = correct_round_up m (denormal_value ebits sbits frac))
  =
  lemma_denormal_lt_half_when_ebits_ge_3 ebits sbits frac;
  lemma_bot_exp_small_when_ebits_ge_3 ebits;
  assert (rat_lt half (mk_int 1));
  assert (rat_lt (denormal_value ebits sbits frac) (mk_int 1));
  match m with NTE -> () | NTA -> ()
  // stored_below_half ebits = true (mk_bot_exp ebits <= -2 < -1) so
  // stored_round_up takes its "false" branch unconditionally; the
  // ground truth also says "false" since value < 1/2 in every mode.

(* ===================================================================
   Theorem 3 (fix correctness): the NEW, renormalized decision is
   correct for every denormal of every format, not just ebits >= 3.
   =================================================================== *)

(* Two congruence facts, proved directly over the `rat` cross-
   multiplication representation (not a general toolkit, just the two
   instances this proof needs: `rat_eq`-equal values agree on being
   `< half` and on being `= half`). Both reduce to pure linear/
   nonlinear integer arithmetic that Z3 discharges directly given
   positivity of both denominators. *)
let lemma_rat_eq_congr_lt_half (a b:rat)
  : Lemma (requires rat_eq a b) (ensures rat_lt a half = rat_lt b half)
  = ()

let lemma_rat_eq_congr_eq_half (a b:rat)
  : Lemma (requires rat_eq a b) (ensures rat_eq a half = rat_eq b half)
  = ()

let lemma_new_decision_correct
    (ebits sbits:nat{ebits >= 2 /\ sbits >= 2}) (m:nearest_mode)
    (frac:pos{frac < pow2 (sbits - 1)})
    (shift:nat) (eff_frac:nat{is_renormalized_of sbits frac shift eff_frac})
  : Lemma (renorm_round_up m (mk_min_exp ebits - shift) eff_frac = correct_round_up m (denormal_value ebits sbits frac))
  =
  let me = mk_min_exp ebits in
  let eff_exp = me - shift in
  // `shift` cannot be 0: that would force `frac = eff_frac + 2^(sbits-1)
  // >= 2^(sbits-1)`, contradicting `frac < 2^(sbits-1)`.
  assert (shift > 0);
  // Reading of `denormal_value` as `rat_from_pow2 frac (me-(sbits-1))`,
  // scaled by the renormalization shift, lands exactly on
  // `renormalized_value sbits eff_exp eff_frac` (both sides are
  // `rat_from_pow2` of the *same* nat, `eff_frac + 2^(sbits-1)`, by
  // `is_renormalized_of`'s defining equation, at the *same* exponent
  // `me - (sbits-1) - shift = eff_exp - (sbits-1)`).
  lemma_rat_from_pow2_scale frac (me - (sbits - 1)) shift;
  assert (rat_eq (denormal_value ebits sbits frac) (renormalized_value sbits eff_exp eff_frac));
  let v = denormal_value ebits sbits frac in
  let w = renormalized_value sbits eff_exp eff_frac in
  lemma_rat_eq_congr_lt_half v w;
  lemma_rat_eq_congr_eq_half v w;
  // `eff_exp <= mk_bot_exp ebits <= -1` always (since `shift >= 1`), so
  // the only two reachable regions are `eff_exp = -1` and
  // `eff_exp < -1` -- matching `renorm_round_up`'s case split exactly,
  // and ruling out the third ("eff_exp >= 0") region `correct_inc`
  // doesn't need to consider here.
  assert (eff_exp <= -1);
  if eff_exp < -1 then begin
    // w = (eff_frac + 2^(sbits-1)) * 2^(eff_exp-(sbits-1)) < 2^(eff_exp+1) <= 1/2.
    assert (eff_exp <= -2);
    let d : nat = sbits - 1 - eff_exp in
    assert (sbits + 1 <= d);
    lemma_pow2_monotone_le (sbits + 1) d;
    assert (rat_lt w half)
  end else begin
    // eff_exp = -1 exactly: w = (eff_frac + 2^(sbits-1)) / 2^sbits;
    // this is = 1/2 iff eff_frac = 0, and > 1/2 otherwise.
    assert (eff_exp = -1);
    if eff_frac = 0 then assert (rat_eq w half) else assert (rat_lt half w)
  end;
  match m with NTE -> () | NTA -> ()

(* ----------------------------------------------------------------- *)
(* Concrete corollary: the fix is correct on the issue's own witness.  *)
(* `frac = 1` (true value 1/4) renormalizes to `eff_exp = -2,           *)
(* eff_frac = 0` (1/4 = 1.0 * 2^-2), which both `renorm_round_up` and   *)
(* `correct_round_up` agree rounds DOWN to 0 -- matching the fixed       *)
(* z3.exe's observed `(_ +zero 2 3)` output and the issue's expected    *)
(* `sat` result.                                                        *)
(* ----------------------------------------------------------------- *)

let lemma_fix_closes_11139 ()
  : Lemma (
      is_renormalized_of 3 1 2 0 /\
      renorm_round_up NTE (mk_min_exp 2 - 2) 0 = false /\
      renorm_round_up NTA (mk_min_exp 2 - 2) 0 = false /\
      correct_round_up NTE (denormal_value 2 3 1) = false /\
      correct_round_up NTA (denormal_value 2 3 1) = false
    )
  = ()
