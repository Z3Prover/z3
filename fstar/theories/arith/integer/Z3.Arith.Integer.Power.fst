module Z3.Arith.Integer.Power

module K = Z3.Arith.Swine.Power

#set-options "--fuel 2 --ifuel 0 --z3rlimit 10 --smtencoding.nl_arith_repr native"

let nonnegative (x:int) (n:nat)
  : Lemma (exp x n == K.power x n) =
  K.rewrite_nonnegative_numeral x n

let negative (x:int) (y:int{y < 0})
  : Lemma (exp x y ==
      (if x == 1 then 1
       else if x == -1 then (if y % 2 == 0 then 1 else -1)
       else 0)) =
  if x == 1 then K.rewrite_one_base y
  else if x == -1 then K.rewrite_minus_one_base y

let zero_exponent (x:int) : Lemma (exp x 0 == 1) =
  K.rewrite_zero x

let one_exponent (x:int) : Lemma (exp x 1 == x) =
  K.rewrite_one x

let one_base (y:int) : Lemma (exp 1 y == 1) =
  K.rewrite_one_base y

let numeral_sound (x y candidate:int)
  : Lemma (requires numeral x y == Some candidate)
          (ensures exp x y == candidate) =
  if y < 0 then negative x y
  else (
    nonnegative x y;
    match K.square_budget 7 x y with
    | Some _ -> ()
    | None -> ())
