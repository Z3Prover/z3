module Z3.Util.List

(* Replacements for FStar.List.Tot functions on lists whose length grows with the
   input proof.  Under Cherry, List.Tot's map, filter and append use one C stack
   frame per element, and its higher-order functions call their argument through
   a closure (FStarLang/FStar#4815).  These versions are tail recursive, and
   [@@@monomorphize] specializes them on lambda arguments.  Each is proved equal to
   its List.Tot counterpart; the SMT patterns let callers' proofs keep reasoning
   about List.Tot. *)

module L = FStar.List.Tot

let lemma_singleton_index (#a:Type) (x:a) (i:nat{i < L.length [x]})
  : Lemma (i == 0) = ()

let rec lemma_rev_acc (#a:Type) (xs acc:list a)
  : Lemma (ensures L.rev_acc xs acc == L.append (L.rev xs) acc) (decreases xs) =
  match xs with
  | [] -> ()
  | x :: rest ->
    lemma_rev_acc rest (x :: acc);
    lemma_rev_acc rest [x];
    L.append_assoc (L.rev rest) [x] acc

let lemma_rev_cons (#a:Type) (x:a) (acc:list a)
  : Lemma (L.rev (x :: acc) == L.append (L.rev acc) [x]) =
  lemma_rev_acc acc [x]

let rec lemma_map_acc (#a #b:Type) (f:a -> b) (xs:list a) (acc:list b)
  : Lemma (ensures map_acc f xs acc == L.append (L.rev acc) (L.map f xs)) (decreases xs) =
  match xs with
  | [] -> L.append_l_nil (L.rev acc)
  | x :: rest ->
    lemma_map_acc f rest (f x :: acc);
    lemma_rev_cons (f x) acc;
    L.append_assoc (L.rev acc) [f x] (L.map f rest)

let lemma_map (#a #b:Type) (f:a -> b) (xs:list a)
  : Lemma (map f xs == L.map f xs) [SMTPat (map f xs)] =
  lemma_map_acc f xs []

let rec lemma_filter_acc (#a:Type) (f:a -> bool) (xs acc:list a)
  : Lemma (ensures filter_acc f xs acc == L.append (L.rev acc) (L.filter f xs)) (decreases xs) =
  match xs with
  | [] -> L.append_l_nil (L.rev acc)
  | x :: rest ->
    if f x then (
      lemma_filter_acc f rest (x :: acc);
      lemma_rev_cons x acc;
      L.append_assoc (L.rev acc) [x] (L.filter f rest))
    else lemma_filter_acc f rest acc

let lemma_filter (#a:Type) (f:a -> bool) (xs:list a)
  : Lemma (filter f xs == L.filter f xs) [SMTPat (filter f xs)] =
  lemma_filter_acc f xs []

let lemma_append (#a:Type) (xs ys:list a)
  : Lemma (append xs ys == L.append xs ys) [SMTPat (append xs ys)] =
  lemma_rev_acc (L.rev xs) ys;
  L.rev_involutive xs

let rec lemma_for_all (#a:Type) (f:a -> bool) (xs:list a)
  : Lemma (ensures for_all f xs == L.for_all f xs) (decreases xs) [SMTPat (for_all f xs)] =
  match xs with
  | [] -> ()
  | _ :: rest -> lemma_for_all f rest

let rec lemma_existsb (#a:Type) (f:a -> bool) (xs:list a)
  : Lemma (ensures existsb f xs == L.existsb f xs) (decreases xs) [SMTPat (existsb f xs)] =
  match xs with
  | [] -> ()
  | _ :: rest -> lemma_existsb f rest
