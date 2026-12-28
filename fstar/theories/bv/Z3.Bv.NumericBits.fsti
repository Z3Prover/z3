module Z3.Bv.NumericBits

#set-options "--fuel 3 --ifuel 1 --z3rlimit 10 --smtencoding.nl_arith_repr native"

module K = Z3.Bv.Bitwise

val lemma_equal_numbers (width:pos) (x:nat{x < pow2 width}) (y:nat{y < pow2 width})
  : Lemma (requires forall (k:nat). k < width ==> K.bit x k == K.bit y k)
          (ensures x == y)

val lemma_small_bit (n k:nat)
  : Lemma (requires n < pow2 k) (ensures not (K.bit n k))

val lemma_power_grows (n:nat)
  : Lemma (n < pow2 n)
