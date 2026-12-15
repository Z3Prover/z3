module Z3.Seq.Character

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

let rec lemma_less_self (xs:list int)
  : Lemma (less xs xs == false) (decreases xs) =
  match xs with [] -> () | _ :: rest -> lemma_less_self rest

let lemma_less_empty (xs:list int) =
  match xs with [] -> () | _ :: _ -> ()

let rec lemma_less_equal_dual (xs ys:list int)
  : Lemma (less_equal xs ys == not (less ys xs)) (decreases xs) =
  match xs, ys with
  | x :: rest, y :: tail -> if x = y then lemma_less_equal_dual rest tail
  | _ -> ()

let lemma_from_code (n:int) = ()
