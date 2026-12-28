module Z3.Bv.NarySubtractionTests

module L = FStar.List.Tot
module N = Z3.Bv.NarySubtraction
module S = Z3.Bv.Semantics

let unary_identity (#n:pos) (x:S.bv n)
  : Lemma (N.evaluate [x] == x) =
  N.lemma_unary x

let left_not_right_association ()
  : Lemma (N.evaluate #8 [10; 3; 2] == 5 /\
           S.bvsub #8 10 (S.bvsub #8 3 2) == 9) =
  assert_norm (N.evaluate #8 [10; 3; 2] == 5);
  assert_norm (S.bvsub #8 10 (S.bvsub #8 3 2) == 9)

let modular_underflow_and_tail_overflow ()
  : Lemma (N.evaluate #8 [1; 2; 3] == 252 /\
           N.evaluate #8 [250; 200; 100] == 206 /\
           N.evaluate #8 [7; 7; 7] == 249) =
  assert_norm (N.evaluate #8 [1; 2; 3] == 252);
  assert_norm (N.evaluate #8 [250; 200; 100] == 206);
  assert_norm (N.evaluate #8 [7; 7; 7] == 249)

let zero_operands ()
  : Lemma (N.evaluate #8 [0; 0; 0] == 0 /\
           N.evaluate #8 [8; 0; 2; 0] == 6 /\
           N.evaluate #8 [0; 1] == 255) =
  assert_norm (N.evaluate #8 [0; 0; 0] == 0);
  assert_norm (N.evaluate #8 [8; 0; 2; 0] == 6);
  assert_norm (N.evaluate #8 [0; 1] == 255)

let narrow_and_wide_words ()
  : Lemma (N.evaluate #1 [0; 1; 1] == 0 /\
           N.evaluate #65 [0; 1; 2] == pow2 65 - 3 /\
           N.evaluate #256 [0; 1; 2] == pow2 256 - 3) =
  assert_norm (N.evaluate #1 [0; 1; 1] == 0);
  assert_norm (N.evaluate #65 [0; 1; 2] == pow2 65 - 3);
  assert_norm (N.evaluate #256 [0; 1; 2] == pow2 256 - 3)

let binary_compatibility (#n:pos) (x y:S.bv n)
  : Lemma (N.evaluate [x; y] == S.bvsub x y) =
  N.lemma_binary x y

let four_argument_lowering (#n:pos) (w x y z:S.bv n)
  : Lemma (N.evaluate [w; x; y; z] ==
           S.bvsub (S.bvsub (S.bvsub w x) y) z) =
  N.lemma_append w [x; y] [z]

let arbitrary_tail_sum (#n:pos) (x y:S.bv n) (tail:list (S.bv n))
  : Lemma (N.evaluate (x :: y :: tail) ==
           S.bvsub x (S.bv_of_int (y + N.sum tail))) =
  N.lemma_tail_sum x (y :: tail)

let append_lowering (#n:pos) (x y:S.bv n) (prefix suffix:list (S.bv n))
  : Lemma (N.evaluate (x :: y :: L.append prefix suffix) ==
           N.fold (N.evaluate (x :: y :: prefix)) suffix) =
  N.lemma_append x (y :: prefix) suffix
