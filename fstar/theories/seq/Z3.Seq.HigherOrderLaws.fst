module Z3.Seq.HigherOrderLaws

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

module Q = Z3.Seq.Semantics

let rec lemma_len_mapi (#a #b:eqtype) (f:int -> a -> b) (k:int) (s:list a)
  : Lemma (Q.len (Q.mapi f k s) == Q.len s) (decreases s) =
  match s with
  | [] -> ()
  | _ :: rest -> lemma_len_mapi f (k + 1) rest

let rec lemma_extract_nat_map (#a #b:eqtype) (f:a -> b) (s:list a) (i n:nat)
  : Lemma (Q.extract_nat (Q.map f s) i n ==
           Q.map f (Q.extract_nat s i n)) (decreases s) =
  match s with
  | [] -> ()
  | _ :: rest ->
    if i > 0 then lemma_extract_nat_map f rest (i - 1) n
    else if n > 0 then lemma_extract_nat_map f rest 0 (n - 1)

let lemma_extract_map (#a #b:eqtype) (f:a -> b) (s:list a) (i n:int)
  : Lemma (Q.extract (Q.map f s) i n == Q.map f (Q.extract s i n)) =
  if i >= 0 && n > 0 then lemma_extract_nat_map f s i n

let rec lemma_extract_nat_mapi (#a #b:eqtype) (f:int -> a -> b) (k:int) (s:list a) (i n:nat)
  : Lemma (Q.extract_nat (Q.mapi f k s) i n ==
           Q.mapi f (k + i) (Q.extract_nat s i n)) (decreases s) =
  match s with
  | [] -> ()
  | _ :: rest ->
    if i > 0 then lemma_extract_nat_mapi f (k + 1) rest (i - 1) n
    else if n > 0 then lemma_extract_nat_mapi f (k + 1) rest 0 (n - 1)

let lemma_extract_mapi (#a #b:eqtype) (f:int -> a -> b) (k:int) (s:list a) (i n:int)
  : Lemma (Q.extract (Q.mapi f k s) i n ==
           Q.mapi f (k + i) (Q.extract s i n)) =
  if i >= 0 && n > 0 then lemma_extract_nat_mapi f k s i n
