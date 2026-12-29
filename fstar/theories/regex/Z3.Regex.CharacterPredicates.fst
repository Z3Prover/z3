module Z3.Regex.CharacterPredicates

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

module C = FStar.Classical

let lemma_minimum (a b:option int) (x:int)
  : Lemma (requires (match minimum a b with None -> True | Some boundary -> x < boundary))
    (ensures (match a with None -> True | Some boundary -> x < boundary) /\
      (match b with None -> True | Some boundary -> x < boundary)) =
  match a, b with Some _, Some _ -> () | _, _ -> ()

let rec lemma_next_constant (p:predicate) (lo x:int) =
  match p with
  | Never | Always -> ()
  | Between a b ->
    lemma_minimum (if lo < a then Some a else None)
      (if lo < b + 1 then Some (b + 1) else None) x
  | Union a b | Inter a b ->
    lemma_minimum (next lo a) (next lo b) x;
    lemma_next_constant a lo x;
    lemma_next_constant b lo x
  | Complement a -> lemma_next_constant a lo x

let rec lemma_same_from (fuel:nat) (lo:int) (p q:predicate)
  : Lemma (requires same_from fuel lo p q)
    (ensures forall (x:int). lo <= x /\ x <= 196607 ==> evaluate p x == evaluate q x)
    (decreases fuel) =
  match minimum (next lo p) (next lo q) with
  | None ->
    let pointwise (x:int)
      : Lemma (lo <= x /\ x <= 196607 ==> evaluate p x == evaluate q x) =
      if lo <= x && x <= 196607 then (
        lemma_minimum (next lo p) (next lo q) x;
        lemma_next_constant p lo x;
        lemma_next_constant q lo x) in
    C.forall_intro pointwise
  | Some boundary ->
    if boundary <= 196607 then lemma_same_from (fuel - 1) boundary p q;
    let pointwise (x:int)
      : Lemma (lo <= x /\ x <= 196607 ==> evaluate p x == evaluate q x) =
      if lo <= x && x <= 196607 && x < boundary then (
        lemma_minimum (next lo p) (next lo q) x;
        lemma_next_constant p lo x;
        lemma_next_constant q lo x) in
    C.forall_intro pointwise

let lemma_equivalent (p q:predicate) =
  lemma_same_from 128 0 p q
