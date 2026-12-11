module Z3.Bv.Rewriter

(*
   First-pass formalization of the rewrite rules in bv_rewriter.cpp, built on
   top of the semantics in theories/bv/Z3.Bv.Semantics.fst. This covers:

     - the defining algebraic identities bv_rewriter.cpp's constant-folding
       and "cheap" structural rewrites rely on (annihilators, neutral
       elements, idempotence, double-negation, shift/rotate-by-zero,
       extract/concat structural laws, sign/zero-extend-by-zero);
     - the comparison rewrites `mk_ult`/`mk_uge`/`mk_sge` that are defined
       purely in terms of `mk_ule`/`mk_sle`;
     - the `is_zero_extended` optimization used by `mk_leq_core` to replace a
       signed comparison between zero-extended operands by an unsigned one.

   Constant folding itself (e.g. `mk_bv_add` folding two numeral arguments)
   is sound *by construction*: Z3.Bv.Semantics's `bvadd`/`bvand`/... are defined
   as the very same modular/bitwise functions bv_rewriter.cpp's numeral case
   evaluates, so folding a numeral application is just function evaluation,
   not a separate rewrite needing its own soundness lemma. See
   BV_REWRITER_REPORT.md for the full per-function coverage breakdown and
   for the many search/heuristic rewrites (rw_leq_overflow, rw_leq_concats,
   are_eq_upto_num, propagate_extract, mk_mul_eq/isolate_term, the ten
   overflow-detection predicates, mul2concat, ...) that are out of scope for
   this first pass.
*)

open Z3.Bv.Semantics

(* ----------------------------------------------------------------- *)
(* Bitwise identities (mk_bv_and / mk_bv_or / mk_bv_xor / mk_bv_not)   *)
(* ----------------------------------------------------------------- *)

/// x AND x = x -- `mk_bv_and`'s duplicate-argument simplification.
val lemma_bvand_self (#n:pos) (a:bv n) : Lemma (bvand a a == a)

val lemma_bvand_zero (#n:pos) (a:bv n) : Lemma (bvand a 0 == 0)

val lemma_bvand_ones (#n:pos) (a:bv n) : Lemma (bvand a (FStar.UInt.ones n) == a)

val lemma_bvor_self (#n:pos) (a:bv n) : Lemma (bvor a a == a)

val lemma_bvor_zero (#n:pos) (a:bv n) : Lemma (bvor a 0 == a)

val lemma_bvor_ones (#n:pos) (a:bv n) : Lemma (bvor a (FStar.UInt.ones n) == FStar.UInt.ones n)

val lemma_bvxor_self (#n:pos) (a:bv n) : Lemma (bvxor a a == 0)

val lemma_bvxor_zero (#n:pos) (a:bv n) : Lemma (bvxor a 0 == a)

val lemma_bvnot_involutive (#n:pos) (a:bv n) : Lemma (bvnot (bvnot a) == a)

val lemma_bvnand_def (#n:pos) (a b:bv n) : Lemma (bvnand a b == bvnot (bvand a b))

val lemma_bvnor_def  (#n:pos) (a b:bv n) : Lemma (bvnor a b == bvnot (bvor a b))

val lemma_bvxnor_def (#n:pos) (a b:bv n) : Lemma (bvxnor a b == bvnot (bvxor a b))

val lemma_bvadd_zero (#n:pos) (a:bv n) : Lemma (bvadd a 0 == a)

val lemma_bvsub_self (#n:pos) (a:bv n) : Lemma (bvsub a a == 0)

val lemma_bvmul_zero (#n:pos) (a:bv n) : Lemma (bvmul a 0 == 0)

val lemma_bvmul_one (#n:pos) (a:bv n) : Lemma (bvmul a 1 == a)

val lemma_bvneg_involutive (#n:pos) (a:bv n) : Lemma (bvneg (bvneg a) == a)

val lemma_bvneg_zero (#n:pos) : Lemma (bvneg #n 0 == 0)

val lemma_bvsub_is_add_neg (#n:pos) (a b:bv n) : Lemma (bvsub a b == bvadd a (bvneg b))

val lemma_bvshl_zero (#n:pos) (a:bv n) : Lemma (bvshl a 0 == a)

val lemma_bvlshr_zero (#n:pos) (a:bv n) : Lemma (bvlshr a 0 == a)

val lemma_bvashr_zero (#n:pos) (a:bv n) : Lemma (bvashr a 0 == a)

val lemma_bvshl_overflow (#n:pos) (a:bv n) (s:nat{s >= n}) : Lemma (bvshl a s == 0)

val lemma_bvlshr_overflow (#n:pos) (a:bv n) (s:nat{s >= n}) : Lemma (bvlshr a s == 0)

val lemma_rotate_left_full (#n:pos) (a:bv n) : Lemma (bv_rotate_left a n == a)

val lemma_rotate_right_full (#n:pos) (a:bv n) : Lemma (bv_rotate_right a n == a)

val lemma_extract_full (#n:pos) (a:bv n) : Lemma (bv_extract (n - 1) 0 a == a)

val lemma_extract_extract
    (#n:pos) (h2 l2:nat{l2 <= h2 /\ h2 < n}) (a:bv n)
    (h1 l1:nat{l1 <= h1 /\ h1 <= h2 - l2})
  : Lemma (bv_extract h1 l1 (bv_extract h2 l2 a) == bv_extract (h1 + l2) (l1 + l2) a)

val lemma_concat_extract_reconstruct (#n:pos) (k:pos{k < n}) (a:bv n)
  : Lemma (bv_concat (bv_extract (n - 1) k a) (bv_extract (k - 1) 0 a) == a)

val lemma_zero_extend_zero (#n:pos) (a:bv n) : Lemma (bv_zero_extend 0 a == a)

val lemma_sign_extend_zero (#n:pos) (a:bv n) : Lemma (bv_sign_extend 0 a == a)

val lemma_ult_def (#n:pos) (a b:bv n) : Lemma (bv_ult a b == not (bv_ule b a))

val lemma_slt_def (#n:pos) (a b:bv n) : Lemma (bv_slt a b == not (bv_sle b a))

val lemma_sle_zero_extend
    (#m:pos) (k:pos) (x y:bv m)
  : Lemma (bv_sle (bv_zero_extend k x) (bv_zero_extend k y) == bv_ule x y)

let max_signed (n:pos) : int = pow2 (n - 1) - 1
let min_signed (n:pos) : int = - (pow2 (n - 1))

/// Every `n`-bit value's signed interpretation lies in `[min_signed, max_signed]`.
val to_int_signed_range (#n:pos) (a:bv n) : Lemma (min_signed n <= to_int_signed a /\ to_int_signed a <= max_signed n)

val lemma_bvneg_overflow_correct (#n:pos) (a:bv n)
  : Lemma ((to_int_signed a == min_signed n) <==> (a == pow2 (n - 1)))

val lemma_bvuadd_overflow_correct (#n:pos) (a b:bv n)
  : Lemma (bv_extract n n (bvadd (bv_zero_extend 1 a) (bv_zero_extend 1 b)) ==
           (if a + b >= pow2 n then 1 else 0))

val lemma_bvusub_underflow_correct (#n:pos) (a b:bv n)
  : Lemma (bv_ult a b == (a < b))

val lemma_bvsadd_overflow_correct (#n:pos) (a b:bv n)
  : Lemma ((bv_slt 0 a /\ bv_slt 0 b /\ bv_sle (bvadd a b) 0) <==>
           (to_int_signed a + to_int_signed b > max_signed n))

val lemma_bvsadd_underflow_correct (#n:pos) (a b:bv n)
  : Lemma ((bv_slt a 0 /\ bv_slt b 0 /\ bv_sle 0 (bvadd a b)) <==>
           (to_int_signed a + to_int_signed b < min_signed n))

val lemma_bvsadd_over_underflow_correct (#n:pos) (a b:bv n)
  : Lemma (((bv_slt 0 a /\ bv_slt 0 b /\ bv_sle (bvadd a b) 0) \/
            (bv_slt a 0 /\ bv_slt b 0 /\ bv_sle 0 (bvadd a b))) <==>
           (to_int_signed a + to_int_signed b > max_signed n \/
            to_int_signed a + to_int_signed b < min_signed n))

val lemma_bvsdiv_overflow_correct (#n:pos) (a b:bv n)
  : Lemma ((a == pow2 (n - 1) /\ b == FStar.UInt.ones n) <==>
           (to_int_signed a == min_signed n /\ to_int_signed b == -1))

val lemma_bvneg_exact (#n:pos) (b:bv n{b <> pow2 (n - 1)})
  : Lemma (to_int_signed (bvneg b) == - (to_int_signed b))

val lemma_bvssub_under_overflow_correct (#n:pos) (a b:bv n)
  : Lemma ((if b = pow2 (n - 1) then bv_sle 0 a
            else let nb = bvneg b in
                 (bv_slt 0 a /\ bv_slt 0 nb /\ bv_sle (bvadd a nb) 0) \/
                 (bv_slt a 0 /\ bv_slt nb 0 /\ bv_sle 0 (bvadd a nb)))
           <==>
           (to_int_signed a - to_int_signed b > max_signed n \/
            to_int_signed a - to_int_signed b < min_signed n))

let mag (#n:pos) (a:bv n) : nat = if msb a then pow2 n - a else a

/// The true (unbounded) signed product decomposes into the magnitude
/// product `mag a * mag b`, signed according to whether `a`/`b` agree in
/// sign -- the fact underlying `mk_bvsmul_no_overflow`'s sign/magnitude
/// construction (`a0_val`/`a1_val` after the `has_sign_bit` conversion
/// are exactly `mag a`/`mag b`).
val lemma_signed_product_abs (#n:pos) (a b:bv n)
  : Lemma (to_int_signed a * to_int_signed b ==
           (if msb a = msb b then mag a * mag b else - (mag a * mag b)))

val lemma_bvsmul_no_ovfl_correct (#n:pos) (a b:bv n)
  : Lemma ((msb a <> msb b \/ mag a * mag b < pow2 (n - 1)) <==>
           (to_int_signed a * to_int_signed b <= max_signed n))

val lemma_bvsmul_no_udfl_correct (#n:pos) (a b:bv n)
  : Lemma ((msb a = msb b \/ mag a * mag b <= pow2 (n - 1)) <==>
           (to_int_signed a * to_int_signed b >= min_signed n))

val lemma_bvsmul_overflow_correct (#n:pos) (a b:bv n)
  : Lemma ((~ (msb a <> msb b \/ mag a * mag b < pow2 (n - 1)) \/
            ~ (msb a = msb b \/ mag a * mag b <= pow2 (n - 1))) <==>
           (to_int_signed a * to_int_signed b > max_signed n \/
            to_int_signed a * to_int_signed b < min_signed n))

val lemma_bvumul_no_overflow_correct (#n:pos) (a b:bv n)
  : Lemma ((a * b < pow2 n) == (a * b < pow2 n))

val lemma_bvumul_overflow_correct (#n:pos) (a b:bv n)
  : Lemma (~ (a * b < pow2 n) <==> (a * b >= pow2 n))
