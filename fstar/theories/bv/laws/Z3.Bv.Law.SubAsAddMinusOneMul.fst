module Z3.Bv.Law.SubAsAddMinusOneMul

module BV = Z3.Bv.Semantics
module M = FStar.Math.Lemmas

let lemma_bv_sub_as_add_minus_one_mul (w:pos) (x y:BV.bv w)
  : Lemma (BV.bvsub #w x y ==
           BV.bvadd #w x (BV.bvmul #w (BV.bv_of_int #w (pow2 w - 1)) y)) =
  let p = pow2 w in
  let c = BV.bv_of_int #w (p - 1) in
  M.small_mod (p - 1) p;
  assert (c == p - 1);
  (* The all-ones numeral is the residue of -1 modulo the word modulus. *)
  M.lemma_mod_plus (-1) 1 p;
  assert ((-1) % p == c);
  M.lemma_mod_mul_distr_l (-1) y p;
  assert (BV.bvmul #w c y == (0 - y) % p);
  M.lemma_mod_plus_distr_r x (0 - y) p;
  assert (BV.bvadd #w x (BV.bvmul #w c y) == (x - y) % p);
  M.lemma_mod_plus (x - y) 1 p;
  assert (BV.bvsub #w x y == (x - y) % p)
