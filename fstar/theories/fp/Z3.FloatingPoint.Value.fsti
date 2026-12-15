module Z3.FloatingPoint.Value

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

(* NaNs have one SMT value; zeros retain their sign. Finite ranks are the
   positive unsigned magnitude encoding within a fixed floating-point format. *)
type value =
  | NaN
  | Zero : negative:bool -> value
  | Infinity : negative:bool -> value
  | Finite : negative:bool -> rank:pos -> normal:bool -> value

let is_nan (x:value) : bool = NaN? x
let is_zero (x:value) : bool = Zero? x
let sign (x:value) : bool =
  match x with Zero n | Infinity n | Finite n _ _ -> n | NaN -> false

let neg (x:value) : value =
  match x with
  | NaN -> NaN
  | Zero n -> Zero (not n)
  | Infinity n -> Infinity (not n)
  | Finite n rank normal -> Finite (not n) rank normal

let absolute (x:value) : value =
  match x with
  | NaN -> NaN
  | Zero _ -> Zero false
  | Infinity _ -> Infinity false
  | Finite _ rank normal -> Finite false rank normal

let magnitude_lt (x y:value) : bool =
  match x, y with
  | Zero _, Finite _ _ _ | Zero _, Infinity _ | Finite _ _ _, Infinity _ -> true
  | Finite _ a _, Finite _ b _ -> a < b
  | _, _ -> false

let less (x y:value) : bool =
  if is_nan x || is_nan y || (is_zero x && is_zero y) then false
  else if sign x <> sign y then sign x
  else if sign x then magnitude_lt y x else magnitude_lt x y

let ieee_equal (x y:value) : bool =
  not (is_nan x || is_nan y) && (x = y || (is_zero x && is_zero y))

let less_equal (x y:value) : bool = less x y || ieee_equal x y

let predicate (op:nat) (x:value) : bool =
  if op = 912 then is_nan x
  else if op = 913 then Infinity? x
  else if op = 914 then is_zero x
  else if op = 915 then (match x with Finite _ _ normal -> normal | _ -> false)
  else if op = 916 then (match x with Finite _ _ normal -> not normal | _ -> false)
  else if op = 917 then not (is_nan x) && sign x
  else if op = 918 then not (is_nan x) && not (sign x)
  else false

let comparison (op:nat) (x y:value) : bool =
  if op = 907 then less x y
  else if op = 908 then less_equal x y
  else if op = 909 then less y x
  else if op = 910 then less_equal y x
  else if op = 911 then ieee_equal x y
  else false

val lemma_neg_twice (x:value) : Lemma (neg (neg x) == x)
val lemma_absolute_twice (x:value) : Lemma (absolute (absolute x) == absolute x)
val lemma_less_self (x:value) : Lemma (less x x == false)
val lemma_nan_comparison (op:nat) (x:value)
  : Lemma (comparison op NaN x == false /\ comparison op x NaN == false)
