module Z3.Bv.Xnor

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

module L = FStar.List.Tot

let lemma_associative (a b c:bool)
  : Lemma (binary (binary a b) c == binary a (binary b c)) = ()

let rec lemma_fold (acc:bool) (rest:list bool)
  : Lemma (fold acc rest ==
      (if L.length rest % 2 = 0 then acc <> xor rest else not (acc <> xor rest)))
      (decreases rest) =
  match rest with
  | [] -> ()
  | x :: tail ->
    lemma_fold (binary acc x) tail;
    assert (L.length tail % 2 = 0 \/ L.length tail % 2 = 1)

let lemma_evaluate (xs:list bool)
  : Lemma (requires Cons? xs)
          (ensures evaluate xs ==
            Some (if complemented (L.length xs) then not (xor xs) else xor xs)) =
  match xs with
  | [] -> ()
  | [_] -> ()
  | x :: y :: rest ->
    lemma_fold (binary x y) rest;
    assert (L.length rest % 2 = 0 \/ L.length rest % 2 = 1)
