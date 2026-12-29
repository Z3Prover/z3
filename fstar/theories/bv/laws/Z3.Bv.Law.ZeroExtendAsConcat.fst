module Z3.Bv.Law.ZeroExtendAsConcat

module BV = Z3.Bv.Semantics

let lemma_bv_zero_extend_as_concat (w k:pos) (x:BV.bv w)
  : Lemma (BV.bv_zero_extend #w k x ==
           BV.bv_concat #k #w (BV.bv_of_int #k 0) x) =
  FStar.Math.Lemmas.small_mod 0 (pow2 k);
  assert (BV.bv_of_int #k 0 == 0);
  assert ((BV.bv_zero_extend #w k x <: nat) == x);
  assert ((BV.bv_concat #k #w (BV.bv_of_int #k 0) x <: nat) == 0 * pow2 w + x)
