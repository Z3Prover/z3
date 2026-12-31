module Z3.Fp.NanWrap

(* ----------------------------------------------------------------- *)
(* Bit-vectors as naturals bounded by width, exactly as the           *)
(* underlying SMT bit-vector theory represents them (no wraparound     *)
(* issues arise below -- every operation here is extraction/            *)
(* concatenation, which `pow2`-arithmetic models exactly).              *)
(* ----------------------------------------------------------------- *)

let lemma_canonical_nan_is_nan (ebits sbits:pos{sbits >= 2})
  : Lemma (is_nan_triple ebits sbits (canonical_nan ebits sbits))
  = ()

(* ----------------------------------------------------------------- *)
(* THE DEFECT, concretely: for any format with at least 2 significand   *)
(* bits (so there is room for a second nonzero significand value),       *)
(* there are *two* distinct, both-valid, both-NaN triples whose `concat` *)
(* (i.e. `wrap(...)`) values differ -- so `fp.isNaN` alone does not       *)
(* pin down a unique wrapped bit-vector, unlike what datatype/UF          *)
(* congruence closure needs to merge them.                                *)
(* ----------------------------------------------------------------- *)

let lemma_defect_concrete (ebits sbits:pos{sbits >= 3})
  : Lemma (let c = canonical_nan ebits sbits in
           let o = other_nan ebits sbits in
           is_valid_triple ebits sbits c /\
           is_valid_triple ebits sbits o /\
           is_nan_triple ebits sbits c /\
           is_nan_triple ebits sbits o /\
           concat ebits sbits c <> concat ebits sbits o)
  = ()

(* ----------------------------------------------------------------- *)
(* THE FIX, concretely: assert, for every relevant FP-sorted term's      *)
(* fresh `(sgn, exp, sig)` triple `t`, the side condition                 *)
(*     is_nan_triple ebits sbits t  ==>  t = canonical_nan ebits sbits    *)
(* (equivalently, on wrapped values: `wrap(n) = wrap(mk_nan(...))`).      *)
(* Under this constraint, *every* valid triple satisfying `is_nan_       *)
(* triple` collapses to the single canonical one, hence to the single    *)
(* canonical `concat` value -- i.e. ordinary syntactic/semantic bit-       *)
(* vector equality (exactly what datatype/UF congruence closure uses)      *)
(* now suffices to merge it with the literal NaN's wrapped value, with      *)
(* zero FP-theory-specific reasoning required downstream.                   *)
(* ----------------------------------------------------------------- *)

let lemma_fix_forces_unique_wrap (ebits sbits:pos{sbits >= 2}) (t:triple)
  : Lemma (requires fixed_constraint ebits sbits t /\ is_nan_triple ebits sbits t)
          (ensures concat ebits sbits t = concat ebits sbits (canonical_nan ebits sbits))
  = ()

(* The fix does not exclude the canonical witness itself (satisfiability *)
(* is preserved: `is_nan` is not made vacuous, unlike the #7431 zero-sign  *)
(* bug -- there, the *entire* two-element domain collapsed to one point;   *)
(* here, only the NaN sub-domain is collapsed, every non-NaN triple is      *)
(* untouched). *)
let lemma_fix_is_satisfiable (ebits sbits:pos{sbits >= 2})
  : Lemma (fixed_constraint ebits sbits (canonical_nan ebits sbits))
  = ()

(* The fix leaves every non-NaN triple's constraint exactly as before     *)
(* (it is a conditional, firing only when `is_nan_triple` holds) -- so it  *)
(* cannot introduce any new unsoundness elsewhere; this is the formal       *)
(* counterpart of "no exponential blowup, no pairwise axioms, and no        *)
(* interference with non-NaN reasoning" that the GitHub thread's              *)
(* @wintersteiger worried a naive fix might cause. *)
let lemma_fix_is_conservative (ebits sbits:pos{sbits >= 2}) (t:triple)
  : Lemma (requires is_valid_triple ebits sbits t /\ ~(is_nan_triple ebits sbits t))
          (ensures fixed_constraint ebits sbits t)
  = ()
