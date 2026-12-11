module Z3.Bv.Law.ExtractLowProduct

module BV = Z3.Bv.Semantics
module M = FStar.Math.Lemmas

private val lemma_low_residue (w:pos) (k:pos{k <= w}) (x:BV.bv w)
  : Lemma (BV.bv_extract #w (k - 1) 0 x == x % pow2 k)

val lemma_bv_extract_low_product (w:pos) (k:pos{k <= w}) (x y:BV.bv w)
  : Lemma (BV.bv_extract #w (k - 1) 0 (BV.bvmul #w x y) ==
           BV.bvmul #k (BV.bv_extract #w (k - 1) 0 x)
                       (BV.bv_extract #w (k - 1) 0 y))
