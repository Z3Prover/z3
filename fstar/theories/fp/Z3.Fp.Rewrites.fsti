(*
   theories/fp/Z3.Fp.Rewrites.fst

   Statements and F* proofs of equality-preservation for the
   *symbolic* (non-constant-folding) rewrite rules of
   src/ast/rewriter/fpa_rewriter.cpp, with respect to the
   axiomatization in theories/fp/Z3.Fp.Semantics.fst.

   Each lemma is annotated with the Z3 function (and source-comment
   rule, where applicable) it formalizes.
*)
module Z3.Fp.Rewrites

open Z3.Fp.Semantics

(* ================================================================= *)
(* neg (mk_neg, fpa_rewriter.cpp 323-355)                              *)
(* ================================================================= *)

(* -nan --> nan *)
val lemma_neg_nan ()
  : Lemma (neg NaN == NaN)

val lemma_neg_pinf ()
  : Lemma (neg (Inf false) == Inf true)

val lemma_neg_ninf ()
  : Lemma (neg (Inf true) == Inf false)

val lemma_neg_neg (x:fp)
  : Lemma (neg (neg x) == x)

val lemma_sub_is_add_neg (add: fp -> fp -> fp -> fp) (rm x y:fp)
  : Lemma (sub add rm x y == add rm x (neg y))

val lemma_abs_nan ()
  : Lemma (abs_fp NaN == NaN)

val lemma_min_nan_left (base: fp -> fp -> fp) (y:fp)
  : Lemma (min_fp base NaN y == y)

val lemma_min_nan_right (base: fp -> fp -> fp) (x:fp)
  : Lemma (requires ~(is_nan x)) (ensures min_fp base x NaN == x)

val lemma_max_nan_left (base: fp -> fp -> fp) (y:fp)
  : Lemma (max_fp base NaN y == y)

val lemma_max_nan_right (base: fp -> fp -> fp) (x:fp)
  : Lemma (requires ~(is_nan x)) (ensures max_fp base x NaN == x)

val lemma_lt_nan (x y:fp)
  : Lemma (requires is_nan x \/ is_nan y) (ensures lt x y == false)

val lemma_lt_ninf_left (y:fp)
  : Lemma (lt (Inf true) y == (not (y = Inf true) && not (is_nan y)))

val lemma_lt_ninf_right (x:fp)
  : Lemma (requires ~(is_ninf x)) (ensures lt x (Inf true) == false)

val lemma_lt_pinf_left (y:fp)
  : Lemma (lt (Inf false) y == false)

val lemma_lt_pinf_right (x:fp)
  : Lemma (requires ~(is_pinf x) /\ ~(is_ninf x))
          (ensures lt x (Inf false) == (not (x = Inf false) && not (is_nan x)))

val lemma_gt_is_flipped_lt (x y:fp)
  : Lemma (gt x y == lt y x)

val lemma_le_nan (x y:fp)
  : Lemma (requires is_nan x \/ is_nan y) (ensures le x y == false)

val lemma_ge_is_flipped_le (x y:fp)
  : Lemma (ge x y == le y x)

val lemma_is_positive_def (x:fp)
  : Lemma (is_positive x == not (is_negative x || is_nan x))

val lemma_pos_neg_exclusive (x:fp)
  : Lemma (~(is_positive x /\ is_negative x))

val lemma_classes_exhaustive (is_subnormal_mag: int -> bool) (x:fp)
  : Lemma (is_nan x || is_inf x || is_zero x
           || is_subnormal is_subnormal_mag x || is_normal is_subnormal_mag x)

val lemma_classes_disjoint (is_subnormal_mag: int -> bool) (x:fp)
  : Lemma ((is_nan x     ==> ~(is_inf x || is_zero x || is_subnormal is_subnormal_mag x || is_normal is_subnormal_mag x)) /\
           (is_inf x     ==> ~(is_zero x || is_subnormal is_subnormal_mag x || is_normal is_subnormal_mag x)) /\
           (is_zero x    ==> ~(is_subnormal is_subnormal_mag x || is_normal is_subnormal_mag x)) /\
           (is_subnormal is_subnormal_mag x ==> ~(is_normal is_subnormal_mag x)))

val lemma_eq_core_refl (x:fp)
  : Lemma (eq_core x x == true)

val lemma_eq_core_sym (x y:fp)
  : Lemma (eq_core x y == eq_core y x)

val lemma_eq_core_trans (x y z:fp)
  : Lemma (requires eq_core x y /\ eq_core y z) (ensures eq_core x z)

val lemma_eq_core_signed_zero ()
  : Lemma (eq_core (Zero false) (Zero true) == false)

val lemma_float_eq_nan_irreflexive (x:fp)
  : Lemma (requires is_nan x) (ensures float_eq x x == false)

val lemma_float_eq_signed_zero ()
  : Lemma (float_eq (Zero false) (Zero true) == true)

val lemma_float_eq_refl_non_nan (x:fp)
  : Lemma (requires ~(is_nan x)) (ensures float_eq x x == true)

val lemma_float_eq_eq_core_agree (x y:fp)
  : Lemma (requires ~(is_nan x) /\ ~(is_nan y) /\
                     ~(is_zero x /\ is_zero y /\ is_negative x <> is_negative y))
          (ensures float_eq x y == eq_core x y)
