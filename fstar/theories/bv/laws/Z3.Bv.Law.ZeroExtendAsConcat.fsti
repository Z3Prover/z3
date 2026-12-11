module Z3.Bv.Law.ZeroExtendAsConcat

module BV = Z3.Bv.Semantics

val lemma_bv_zero_extend_as_concat (w k:pos) (x:BV.bv w)
  : Lemma (BV.bv_zero_extend #w k x ==
           BV.bv_concat #k #w (BV.bv_of_int #k 0) x)
