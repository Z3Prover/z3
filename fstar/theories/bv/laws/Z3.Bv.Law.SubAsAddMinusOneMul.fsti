module Z3.Bv.Law.SubAsAddMinusOneMul

module BV = Z3.Bv.Semantics
module M = FStar.Math.Lemmas

val lemma_bv_sub_as_add_minus_one_mul (w:pos) (x y:BV.bv w)
  : Lemma (BV.bvsub #w x y ==
           BV.bvadd #w x (BV.bvmul #w (BV.bv_of_int #w (pow2 w - 1)) y))
