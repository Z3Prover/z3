module Z3.Bv.Law.ExtractWithinConcatLow

module BV = Z3.Bv.Semantics
module S = Z3.Bv.Soundness

let lemma_bv_extract_within_concat_low (m n:pos) (x:BV.bv m) (y:BV.bv n)
                                       (hi:nat{hi < n}) (lo:nat{lo <= hi})
  : Lemma (BV.bv_extract #(m + n) hi lo (BV.bv_concat #m #n x y) ==
           BV.bv_extract #n hi lo y) =
  (* The high operand contributes a multiple of 2^n, so it cannot
     affect any of the selected bits lo through hi. *)
  assert (BV.bv_concat #m #n x y == x * pow2 n + y);
  S.lemma_extract_concat_low n x y hi lo
