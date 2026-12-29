module Z3.Bv.Law.ExtractLowAcrossConcat

module BV = Z3.Bv.Semantics
module S = Z3.Bv.Soundness

let lemma_bv_extract_low_across_concat (m n:pos) (k:pos{k <= m})
                                       (x:BV.bv m) (y:BV.bv n)
  : Lemma (BV.bv_extract #(m + n) (n + k - 1) 0 (BV.bv_concat #m #n x y) ==
           BV.bv_concat #k #n (BV.bv_extract #m (k - 1) 0 x) y) =
  let z = BV.bv_concat #m #n x y in
  let low_x = BV.bv_extract #m (k - 1) 0 x in
  assert_norm (pow2 0 == 1);
  assert (z == x * pow2 n + y);
  assert (low_x == x % pow2 k);
  assert (BV.bv_extract #(m + n) (n + k - 1) 0 z == z % pow2 (k + n));
  assert (BV.bv_concat #k #n low_x y == low_x * pow2 n + y);
  (* Since y fits in n bits, the reduction only truncates the high word. *)
  S.lemma_extract_low_concat k n x y
