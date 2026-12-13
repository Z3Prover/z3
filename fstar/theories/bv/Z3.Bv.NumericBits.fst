module Z3.Bv.NumericBits

#set-options "--fuel 3 --ifuel 1 --z3rlimit 10 --smtencoding.nl_arith_repr native"

module BV = Z3.Bv.Soundness
module K = Z3.Bv.Bitwise
module M = FStar.Math.Lemmas

#push-options "--fuel 0 --ifuel 0"
private let rec lemma_quotients (width:pos) (x:nat{x < pow2 width}) (y:nat{y < pow2 width})
                               (start count:nat)
  : Lemma (requires start + count == width /\
                    (forall (k:nat). k < width ==> K.bit x k == K.bit y k))
          (ensures x / pow2 start == y / pow2 start)
          (decreases count)
  =
  if count = 0 then (
    M.small_div x (pow2 width);
    M.small_div y (pow2 width))
  else (
    assert (count > 0 /\ start < width) by (FStar.Tactics.V2.smt_sync' 0 0);
    assert (K.bit x start == K.bit y start);
    lemma_quotients width x y (start + 1) (count - 1);
    M.small_div 0 (pow2 (start + 1));
    M.lemma_div_le 0 x (pow2 (start + 1));
    M.lemma_div_le 0 y (pow2 (start + 1));
    assert_norm (K.bit x start == ((x / pow2 start) % 2 <> 0));
    assert_norm (K.bit y start == ((y / pow2 start) % 2 <> 0));
    BV.lemma_projection_step x start (K.bit x start) (x / pow2 (start + 1));
    BV.lemma_projection_step y start (K.bit y start) (y / pow2 (start + 1)))

let lemma_equal_numbers width x y =
  lemma_quotients width x y 0 width;
  assert_norm (pow2 0 == 1);
  BV.lemma_div_one x;
  BV.lemma_div_one y
#pop-options

let lemma_small_bit n k =
  M.small_div n (pow2 k)

let rec lemma_power_grows (n:nat) : Lemma (n < pow2 n) (decreases n) =
  if n = 0 then assert_norm (pow2 0 == 1)
  else (
    lemma_power_grows (n - 1);
    M.pow2_double_mult (n - 1))
