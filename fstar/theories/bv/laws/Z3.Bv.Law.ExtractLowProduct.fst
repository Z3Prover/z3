module Z3.Bv.Law.ExtractLowProduct

module BV = Z3.Bv.Semantics
module M = FStar.Math.Lemmas

private let lemma_low_residue (w:pos) (k:pos{k <= w}) (x:BV.bv w)
  : Lemma (BV.bv_extract #w (k - 1) 0 x == x % pow2 k) =
  assert_norm (pow2 0 == 1);
  assert (x / 1 == x)

let lemma_bv_extract_low_product (w:pos) (k:pos{k <= w}) (x y:BV.bv w)
  : Lemma (BV.bv_extract #w (k - 1) 0 (BV.bvmul #w x y) ==
           BV.bvmul #k (BV.bv_extract #w (k - 1) 0 x)
                       (BV.bv_extract #w (k - 1) 0 y)) =
  let p = pow2 k in
  let z = BV.bvmul #w x y in
  let lx = BV.bv_extract #w (k - 1) 0 x in
  let ly = BV.bv_extract #w (k - 1) 0 y in
  lemma_low_residue w k z;
  assert (z == (x * y) % pow2 w);
  (* Reduction at width w does not change the residue at width k. *)
  M.pow2_modulo_modulo_lemma_1 (x * y) k w;
  lemma_low_residue w k x;
  lemma_low_residue w k y;
  M.lemma_mod_mul_distr_l x y p;
  M.lemma_mod_mul_distr_r (x % p) y p;
  assert (BV.bvmul #k lx ly == (lx * ly) % p)
