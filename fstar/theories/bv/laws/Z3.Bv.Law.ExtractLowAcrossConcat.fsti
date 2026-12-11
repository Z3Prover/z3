module Z3.Bv.Law.ExtractLowAcrossConcat

module BV = Z3.Bv.Semantics
module S = Z3.Bv.Soundness

val lemma_bv_extract_low_across_concat (m n:pos) (k:pos{k <= m})
                                       (x:BV.bv m) (y:BV.bv n)
  : Lemma (BV.bv_extract #(m + n) (n + k - 1) 0 (BV.bv_concat #m #n x y) ==
           BV.bv_concat #k #n (BV.bv_extract #m (k - 1) 0 x) y)
