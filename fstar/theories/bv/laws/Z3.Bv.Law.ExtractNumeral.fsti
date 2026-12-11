module Z3.Bv.Law.ExtractNumeral

module BV = Z3.Bv.Semantics
module M = FStar.Math.Lemmas

(* At the value level neither numeral conversion changes its argument:
   n fits the input width, and the remainder fits the slice width. *)
val lemma_bv_extract_numeral (w:pos) (n:nat{n < pow2 w})
                             (hi:nat{hi < w}) (lo:nat{lo <= hi})
  : Lemma (BV.bv_extract #w hi lo (BV.bv_of_int #w n) ==
           BV.bv_of_int #(hi - lo + 1) ((n / pow2 lo) % pow2 (hi - lo + 1)))

open Z3.Ast.Syntax
module B = Z3.Bv.Syntax
module S = Z3.Bv.Soundness
module R = Z3.Proof.Clause

(* The expression recognizers have a width limit; it is needed only for
   this application of the law, not for lemma_bv_extract_numeral. *)
val lemma_bv_extract_numeral_in_model (number:expr -> GTot int) (truth:expr -> GTot bool)
    (w:pos{w <= B.max_width}) (n:nat{n < pow2 w})
    (hi:nat{hi < w}) (lo:nat{lo <= hi})
  : Lemma (requires S.order_model number truth)
          (ensures (let d = hi - lo + 1 in
                    truth (R.mk_eq_expr (B.order_slice w hi lo (B.literal w n))
                                        (B.literal d ((n / pow2 lo) % pow2 d)))))
