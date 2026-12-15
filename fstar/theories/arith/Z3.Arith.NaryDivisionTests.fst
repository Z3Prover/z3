module Z3.Arith.NaryDivisionTests

open FStar.Real
module N = Z3.Arith.NaryDivision

let integer_zero (x:int) : int = x + 7
let real_zero (x:real) : real = x +. 1.0R

let integer_left_association ()
  : Lemma (N.integer_div integer_zero [8; 4; 2] == 1 /\
           N.integer_step integer_zero 8 (N.integer_step integer_zero 4 2) == 4) =
  assert_norm (N.integer_div integer_zero [8; 4; 2] == 1);
  assert_norm (N.integer_step integer_zero 8 (N.integer_step integer_zero 4 2) == 4)

let integer_negative_divisors ()
  : Lemma (N.integer_div integer_zero [-9; -2; -2] == -2 /\
           N.integer_step integer_zero (-9) 4 == -3) =
  assert_norm (N.integer_div integer_zero [-9; -2; -2] == -2);
  assert_norm (N.integer_step integer_zero (-9) 4 == -3)

let integer_zero_choices ()
  : Lemma (N.integer_div integer_zero [12; 0; 2] == 9 /\
           N.integer_div integer_zero [12; 2; 0] == 13 /\
           N.integer_div integer_zero [8; 0; 0] == 22) =
  assert_norm (N.integer_div integer_zero [12; 0; 2] == 9);
  assert_norm (N.integer_div integer_zero [12; 2; 0] == 13);
  assert_norm (N.integer_div integer_zero [8; 0; 0] == 22)

let real_left_association ()
  : Lemma (N.real_div real_zero [8.0R; 4.0R; 2.0R] == 1.0R /\
           N.real_step real_zero 8.0R (N.real_step real_zero 4.0R 2.0R) == 4.0R) =
  N.lemma_real_lowering real_zero 8.0R 4.0R [2.0R]

let integer_symbolic_zero (on_zero:int -> GTot int) (x y:int)
  : Lemma (N.integer_div on_zero [x; 0; y] ==
           N.integer_step on_zero (on_zero x) y) =
  N.lemma_integer_lowering on_zero x 0 [y]

let real_symbolic_zero (on_zero:real -> GTot real) (x y:real)
  : Lemma (N.real_div on_zero [x; 0.0R; y] ==
           N.real_step on_zero (on_zero x) y) =
  N.lemma_real_lowering on_zero x 0.0R [y]

let real_zero_choices ()
  : Lemma (N.real_div real_zero [8.0R; 0.0R; 2.0R] == 9.0R /. 2.0R /\
           N.real_div real_zero [8.0R; 2.0R; 0.0R] == 5.0R /\
           N.real_div real_zero [8.0R; 0.0R; 0.0R] == 10.0R) =
  N.lemma_real_lowering real_zero 8.0R 0.0R [2.0R];
  N.lemma_real_lowering real_zero 8.0R 2.0R [0.0R];
  N.lemma_real_lowering real_zero 8.0R 0.0R [0.0R]

let four_argument_lowering (#a:Type0) (divide:a -> a -> GTot a) (w x y z:a)
  : Lemma (N.left_fold divide w [x; y; z] ==
           divide (divide (divide w x) y) z) =
  N.lemma_left_fold_append divide w [x; y] [z]

let integer_existing_interpretation (divide:int -> int -> GTot int) (a b c:int)
  : Lemma (requires forall (x y:int). y <> 0 ==> divide x y == x / y)
          (ensures N.integer_div (fun x -> divide x 0) [a; b; c] ==
                   divide (divide a b) c) =
  N.lemma_integer_interpretation divide a b [c]

let real_existing_interpretation (divide:real -> real -> GTot real) (a b c:real)
  : Lemma (requires forall (x y:real). ~(y == 0.0R) ==> divide x y == x /. y)
          (ensures N.real_div (fun x -> divide x 0.0R) [a; b; c] ==
                   divide (divide a b) c) =
  N.lemma_real_interpretation divide a b [c]
