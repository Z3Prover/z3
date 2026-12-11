module Z3.Bv.Law.FactorCommonRightOperand

module BV = Z3.Bv.Semantics
module M = FStar.Math.Lemmas

val lemma_bv_factor_common_right_operand (w:pos) (a b x:BV.bv w)
  : Lemma (BV.bvadd #w (BV.bvmul #w a x) (BV.bvmul #w b x) ==
           BV.bvmul #w (BV.bvadd #w a b) x)
