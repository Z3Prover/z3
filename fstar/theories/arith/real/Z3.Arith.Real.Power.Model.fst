module Z3.Arith.Real.Power.Model

open FStar.Real
module C = FStar.Classical
module ID = FStar.IndefiniteDescription
module R = Z3.Arith.Real.Power

#set-options "--fuel 1 --ifuel 0 --z3rlimit 10"

let classify (y:real) : GTot (c:R.classification{R.represents c y}) =
  let rational = fun (r:R.fraction) -> R.value r == y in
  if ID.strong_excluded_middle (exists (r:R.fraction). rational r)
  then R.Rational (ID.indefinite_description_ghost R.fraction rational)
  else R.Irrational

let classifier (_:unit) : GTot R.classifier =
  let c = fun (y:real) -> classify y in
  C.forall_intro (fun (y:real) -> assert (R.represents (c y) y));
  c

let zero_exponent (x:real) : Lemma (value x zero == one) =
  reveal_opaque (`%value) (value x zero);
  R.zero_exponent (classifier ()) x

let one_exponent (x:real) : Lemma (value x one == x) =
  reveal_opaque (`%value) (value x one);
  R.one_exponent (classifier ()) x

let one_base (y:real) : Lemma (value one y == one) =
  reveal_opaque (`%value) (value one y);
  R.one_base (classifier ()) y

let zero_base (y:real) : Lemma (value zero y == (if y == zero then one else zero)) =
  reveal_opaque (`%value) (value zero y);
  R.zero_base (classifier ()) y

let positive_base (x:real{x >. zero}) (y:real) : Lemma (value x y >. zero) =
  reveal_opaque (`%value) (value x y);
  R.positive_base (classifier ()) x y

let natural (x:real) (n:nat)
  : Lemma (value x (of_int n) == Z3.Arith.Rewriter.Power.ipow x n) =
  reveal_opaque (`%value) (value x (of_int n));
  R.natural_bridge (classifier ()) x n
