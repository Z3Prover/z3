module Z3.Bv.ShiftArithmetic

#set-options "--fuel 0 --ifuel 0 --z3rlimit 10 --smtencoding.nl_arith_repr native"

module K = Z3.Bv.Bitwise
module M = FStar.Math.Lemmas
open Z3.Ast.Syntax
module BV = Z3.Bv.Soundness
module N = Z3.Bv.NumericBits
module S = Z3.Bv.Slice
module U = FStar.UInt
module O = Z3.Bv.ModularOrder

let lemma_left_bit width x amount k =
  assert (0 <= x * pow2 amount);
  M.pow2_modulo_division_lemma_1 (x * pow2 amount) k width;
  M.pow2_modulo_modulo_lemma_1 ((x * pow2 amount) / pow2 k) 1 (width - k);
  assert_norm (pow2 1 == 2);
  if k < amount then (
    M.pow2_multiplication_division_lemma_1 x k amount;
    M.pow2_multiplication_modulo_lemma_1 x 1 (amount - k);
    assert_norm (K.bit ((x * pow2 amount) % pow2 width) k ==
                 ((((x * pow2 amount) % pow2 width) / pow2 k) % 2 <> 0)))
  else (
    M.pow2_multiplication_division_lemma_2 x k amount;
    assert_norm (K.bit ((x * pow2 amount) % pow2 width) k ==
                 ((((x * pow2 amount) % pow2 width) / pow2 k) % 2 <> 0));
    assert_norm (K.bit x (k - amount) == ((x / pow2 (k - amount)) % 2 <> 0)))

let lemma_product modulus x y amount =
  M.paren_mul_right x (pow2 amount) y;
  M.paren_mul_right x y (pow2 amount);
  assert ((x * pow2 amount) * y == (y * x) * pow2 amount);
  M.lemma_mod_mul_distr_l (x * pow2 amount) y modulus;
  M.lemma_mod_mul_distr_l (y * x) (pow2 amount) modulus

let lemma_compose width x a b =
  let modulus = pow2 width in
  O.lemma_add modulus a b;
  M.lemma_mod_mul_distr_l (x * pow2 a) (pow2 b) modulus;
  M.paren_mul_right x (pow2 a) (pow2 b);
  M.pow2_plus a b;
  assert ((x * pow2 a) * pow2 b == x * pow2 (a + b));
  if a + b < modulus then ()
  else (
    N.lemma_power_grows width;
    M.pow2_multiplication_modulo_lemma_1 x width (a + b))

#push-options "--fuel 3 --ifuel 1"
let lemma_left_value number e amount x width =
  S.lemma_classify e width (S.VariableShift S.Left width amount x);
  assert (BV.range_model number);
  assert (0 <= number x /\ 0 <= number amount /\ number amount < pow2 width);
  M.small_mod (number amount) (pow2 width);
  assert (U.to_uint_t width (number amount) == number amount);
  let result = (number x * pow2 (number amount)) % pow2 width in
  M.lemma_mod_lt (number x * pow2 (number amount)) (pow2 width);
  let at (k:nat) : Lemma (k < width ==> K.bit (number e) k == K.bit result k) =
    if k < width then (
      assert (K.bit (number e) k ==
              S.primitive number k (S.VariableShift S.Left width amount x));
      lemma_left_bit width (number x) (number amount) k) in
  FStar.Classical.forall_intro at;
  N.lemma_equal_numbers width (number e) result
#pop-options
