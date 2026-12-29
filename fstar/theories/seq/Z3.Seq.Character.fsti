module Z3.Seq.Character

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

let valid_code (n:int) = 0 <= n && n <= 196607
let rec less (xs ys:list int) : Tot bool (decreases xs) =
  match xs, ys with
  | [], [] -> false
  | [], _ :: _ -> true
  | _ :: _, [] -> false
  | x :: rest, y :: tail -> if x = y then less rest tail else x < y
let rec less_equal (xs ys:list int) : Tot bool (decreases xs) =
  match xs, ys with
  | [], _ -> true
  | _ :: _, [] -> false
  | x :: rest, y :: tail -> if x = y then less_equal rest tail else x < y
let from_code (n:int) : list int = if valid_code n then [n] else []
let to_code (xs:list int) : int = match xs with [n] -> n | _ -> -1
let is_digit (xs:list int) : bool =
  match xs with [n] -> 48 <= n && n <= 57 | _ -> false

val lemma_less_self (xs:list int) : Lemma (less xs xs == false)
val lemma_less_empty (xs:list int)
  : Lemma (less xs [] == false /\ less [] xs == (xs <> []))
val lemma_less_equal_dual (xs ys:list int)
  : Lemma (less_equal xs ys == not (less ys xs))
val lemma_from_code (n:int)
  : Lemma (requires valid_code n) (ensures from_code n == [n])
