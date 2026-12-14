module Z3.Arena.FiniteField.RewriterTests

open Z3.Arena.FiniteField.Rewriter

let zero : node = { op = 1ul; left = 0ul; right = 0ul; value = 0ul; depth = 0ul }
let sample : packet = {
  n0 = { zero with op = 2ul }; n1 = zero; n2 = zero; n3 = zero;
  n4 = zero; n5 = zero; n6 = zero; n7 = zero;
  n8 = zero; n9 = zero; n10 = zero; n11 = zero;
  n12 = zero; n13 = zero; n14 = zero; n15 = zero;
  modulus = 2ul; source = 0ul; target = 1ul;
}
let controls () : Lemma True =
  assert_norm (checked sample);
  assert_norm (not (checked { sample with modulus = 4ul }));
  assert_norm (not (checked { sample with target = 16ul }));
  assert_norm (not (checked { sample with n0 = { zero with op = 3ul; depth = 1ul } }));
  assert_norm (not (checked { sample with n0 = { zero with op = 2ul; value = 3ul } }));
  assert_norm (not (checked { sample with n0 = { zero with value = 2ul } }));
  assert_norm (not (checked { sample with n1 = { zero with op = 6ul } }))
