module Z3.Fp.NanCongruence

(* ----------------------------------------------------------------- *)
(* FP values, with NaN payloads modeled explicitly (`nat`) so that     *)
(* "different bit-pattern, same semantic NaN" is representable at all. *)
(* ----------------------------------------------------------------- *)

let lemma_fp_eq_equivalence ()
  : Lemma ((forall a. fp_eq a a) /\
           (forall a b. fp_eq a b ==> fp_eq b a) /\
           (forall a b c. fp_eq a b /\ fp_eq b c ==> fp_eq a c))
  = ()

(* The RAW/bit-exact equality actually used once an `fpval` is nested   *)
(* inside another theory's term (e.g. as a datatype field): it           *)
(* distinguishes NaN payloads, exactly like ordinary bit-vector          *)
(* equality would. *)
let lemma_raw_eq_equivalence ()
  : Lemma ((forall a. raw_eq a a) /\
           (forall a b. raw_eq a b ==> raw_eq b a) /\
           (forall a b c. raw_eq a b /\ raw_eq b c ==> raw_eq a c))
  = ()

(* `raw_eq` is strictly finer than `fp_eq`: it implies it, but not       *)
(* conversely (two differently-payloaded NaNs are a counterexample).     *)
let lemma_raw_eq_refines_fp_eq ()
  : Lemma ((forall a b. raw_eq a b ==> fp_eq a b) /\
           (fp_eq (NaN 0) (NaN 2) /\ ~(raw_eq (NaN 0) (NaN 2))))
  = ()

(* ----------------------------------------------------------------- *)
(* The datatype wrapper, and the two candidate notions of equality on   *)
(* wrapped values: the CORRECT one (`dt_eq_correct`, built from           *)
(* `fp_eq`, i.e. what a congruence-respecting combination must use),      *)
(* and the BUGGY one actually computed when the datatype theory's own     *)
(* congruence closure is applied to the raw encoding (`dt_eq_buggy`,       *)
(* built from `raw_eq`).                                                   *)
(* ----------------------------------------------------------------- *)

let lemma_dt_eq_correct_is_congruence ()
  : Lemma (forall x y. fp_eq x y <==> dt_eq_correct (Flt x) (Flt y))
  = ()

(* THE DEFECT: `dt_eq_buggy` is *not* a congruence of `fp_eq` for         *)
(* `Flt` -- it fails to merge two `Flt`-wrapped values whose underlying   *)
(* FP values the FP theory itself considers equal (both NaN). *)
let lemma_dt_eq_buggy_is_not_a_congruence ()
  : Lemma (fp_eq (NaN 1) (NaN 2) /\ ~(dt_eq_buggy (Flt (NaN 1)) (Flt (NaN 2))))
  = ()

(* ----------------------------------------------------------------- *)
(* Reproduction of #7842's exact invalid model: let `x`'s underlying     *)
(* FP value be the selector-produced NaN payload `2` (standing for the    *)
(* reported `0x7f800002`), and let the literal canonical NaN in the       *)
(* assertion be payload `1` (`0x7f800001`). `fp.isNaN(getFlt_1 x)` holds   *)
(* (the FP-level predicate only inspects the exponent/significand          *)
(* pattern, true for any NaN payload), yet `distinct x (Flt (NaN 1))`      *)
(* is -- incorrectly -- accepted, because `dt_eq_buggy` is what the        *)
(* datatype theory's congruence closure actually consults.                 *)
(* ----------------------------------------------------------------- *)

let lemma_reproduces_invalid_model ()
  : Lemma (let x : dtval = Flt (NaN 2) in
           let canonical : dtval = Flt (NaN 1) in
           is_nan_val (NaN 2) /\                     // fp.isNaN(getFlt_1 x) holds
           ~(dt_eq_buggy x canonical) /\              // distinct x canonical "succeeds" (buggy)
           dt_eq_correct x canonical)                  // ... yet they ARE FP-equal (ground truth)
  = ()

(* ----------------------------------------------------------------- *)
(* THE FIX (as floated by @wintersteiger in the thread): canonicalize    *)
(* any FP-sorted sub-term to a single representative NaN *before* it      *)
(* participates in any cross-theory equality --                           *)
(*     canonicalize(v) = if is_nan(v) then NaN(0) else v                   *)
(* -- and then compare with the (otherwise-buggy) raw/bit-exact            *)
(* equality. This file proves this is *exactly* equivalent to directly     *)
(* using the correct FP-level equality, for every pair of values and        *)
(* every `Flt`-wrapping context -- i.e. canonicalizing at the boundary       *)
(* is a sufficient and exact repair, matching the thread's own later         *)
(* confirmation ("I tried NaN normalization in unwrap... it fixes the         *)
(* original reproducer").                                                     *)
(* ----------------------------------------------------------------- *)

let lemma_canonicalize_then_raw_eq_correct ()
  : Lemma (forall (v w:fpval). raw_eq (canonicalize v) (canonicalize w) <==> fp_eq v w)
  = ()

let lemma_fix_restores_congruence ()
  : Lemma (forall (v w:fpval).
             dt_eq_buggy (Flt (canonicalize v)) (Flt (canonicalize w)) <==> dt_eq_correct (Flt v) (Flt w))
  = ()

(* The fix closes the exact counterexample from `lemma_dt_eq_buggy_      *)
(* is_not_a_congruence`/`lemma_reproduces_invalid_model` above: once      *)
(* both NaN payloads are canonicalized, the (still bit-exact) `dt_eq_     *)
(* buggy` now agrees with the correct, FP-aware notion. *)
let lemma_fix_closes_the_gap ()
  : Lemma (dt_eq_buggy (Flt (canonicalize (NaN 2))) (Flt (canonicalize (NaN 1))))
  = ()

(* ----------------------------------------------------------------- *)
(* Caveat (recorded, not proved away): the thread's own follow-up        *)
(* notes that canonicalizing only at one specific `unwrap` call site      *)
(* leaves OTHER cross-theory contexts unrepaired (e.g. a raw `(fp ...)`    *)
(* term reaching a UF argument position directly, bypassing that one      *)
(* wrap/unwrap bridge). The theorems above establish that canonicalizing  *)
(* is the *right* transformation wherever it is applied; they do not      *)
(* establish -- and the open thread confirms this is still unresolved --  *)
(* that today's code applies it at *every* FP-value crossing point in     *)
(* the solver (datatypes, arrays, and plain UF arguments alike).          *)
(* ----------------------------------------------------------------- *)
