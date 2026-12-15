module Z3.Regex.CharacterPredicates

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

type predicate =
  | Never
  | Always
  | Between : int -> int -> predicate
  | Union : predicate -> predicate -> predicate
  | Inter : predicate -> predicate -> predicate
  | Complement : predicate -> predicate
let rec evaluate (p:predicate) (x:int) : Tot bool =
  match p with
  | Never -> false
  | Always -> true
  | Between lo hi -> lo <= x && x <= hi
  | Union a b -> evaluate a x || evaluate b x
  | Inter a b -> evaluate a x && evaluate b x
  | Complement a -> not (evaluate a x)
let minimum (a b:option int) : option int =
  match a, b with
  | None, _ -> b
  | _, None -> a
  | Some x, Some y -> Some (if x <= y then x else y)
let rec next (lo:int) (p:predicate) : Tot (option int) =
  match p with
  | Never | Always -> None
  | Between a b ->
    minimum (if lo < a then Some a else None)
            (if lo < b + 1 then Some (b + 1) else None)
  | Union a b | Inter a b -> minimum (next lo a) (next lo b)
  | Complement a -> next lo a
let rec same_from (fuel:nat) (lo:int) (p q:predicate) : Tot bool (decreases fuel) =
  if fuel = 0 || evaluate p lo <> evaluate q lo then false
  else match minimum (next lo p) (next lo q) with
  | None -> true
  | Some boundary ->
    if boundary > 196607 then true else same_from (fuel - 1) boundary p q
let equivalent (p q:predicate) = same_from 128 0 p q

val lemma_next_constant (p:predicate) (lo x:int)
  : Lemma (requires lo <= x /\
      (match next lo p with None -> True | Some boundary -> x < boundary))
    (ensures evaluate p x == evaluate p lo)
val lemma_same_from (fuel:nat) (lo:int) (p q:predicate)
  : Lemma (requires same_from fuel lo p q)
    (ensures forall (x:int). lo <= x /\ x <= 196607 ==> evaluate p x == evaluate q x)
val lemma_equivalent (p q:predicate)
  : Lemma (requires equivalent p q)
    (ensures forall (x:int). 0 <= x /\ x <= 196607 ==> evaluate p x == evaluate q x)
