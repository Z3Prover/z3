module Z3.Bv.Law.FactorCommonRightOperand

module BV = Z3.Bv.Semantics
module M = FStar.Math.Lemmas

let lemma_bv_factor_common_right_operand (w:pos) (a b x:BV.bv w)
  : Lemma (BV.bvadd #w (BV.bvmul #w a x) (BV.bvmul #w b x) ==
           BV.bvmul #w (BV.bvadd #w a b) x) =
  let p = pow2 w in
  let ax = a * x in
  let bx = b * x in
  M.lemma_mod_plus_distr_l ax bx p;
  M.lemma_mod_plus_distr_r (ax % p) bx p;
  assert (BV.bvadd #w (BV.bvmul #w a x) (BV.bvmul #w b x) == (ax + bx) % p);
  M.distributivity_add_left a b x;
  M.lemma_mod_mul_distr_l (a + b) x p;
  assert (BV.bvmul #w (BV.bvadd #w a b) x == ((a + b) * x) % p)
