module Z3.Arith.Integer.Power

module K = Z3.Arith.Swine.Power

#set-options "--fuel 2 --ifuel 0 --z3rlimit 10 --smtencoding.nl_arith_repr native"

(* Native Int power truncates negative powers of non-unit bases. *)
let exp (x y:int) : int =
  if y < 0 && x <> 1 && x <> -1 then 0 else K.exp x y

val nonnegative (x:int) (n:nat)
  : Lemma (exp x n == K.power x n)

val negative (x:int) (y:int{y < 0})
  : Lemma (exp x y ==
      (if x == 1 then 1
       else if x == -1 then (if y % 2 == 0 then 1 else -1)
       else 0))

val zero_exponent (x:int) : Lemma (exp x 0 == 1)

val one_exponent (x:int) : Lemma (exp x 1 == x)

val one_base (y:int) : Lemma (exp 1 y == 1)

let numeral (x y:int) : option int =
  if y < 0 then
    Some (if x = 1 then 1
          else if x = -1 then (if y % 2 = 0 then 1 else -1)
          else 0)
  else if y <= 64 then K.square_budget 7 x y
  else None

val numeral_sound (x y candidate:int)
  : Lemma (requires numeral x y == Some candidate)
          (ensures exp x y == candidate)
