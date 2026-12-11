module Z3.Proof.Index

let rec lemma_opt_map_acc (#a #b:Type) (f:a -> option b) (xs:list a) (acc:list b)
  : Lemma (ensures opt_map_acc f xs acc ==
                   (match opt_map f xs with
                    | Some ys -> Some (FStar.List.Tot.append (FStar.List.Tot.rev acc) ys)
                    | None -> None))
          (decreases xs) =
  match xs with
  | [] -> FStar.List.Tot.append_l_nil (FStar.List.Tot.rev acc)
  | x :: rest ->
    match f x with
    | Some y ->
      lemma_opt_map_acc f rest (y :: acc);
      Z3.Util.List.lemma_rev_cons y acc;
      (match opt_map f rest with
       | Some ys -> FStar.List.Tot.append_assoc (FStar.List.Tot.rev acc) [y] ys
       | None -> ())
    | None -> ()

let lemma_opt_map_tail (#a #b:Type) (f:a -> option b) (xs:list a)
  : Lemma (opt_map_tail f xs == opt_map f xs) [SMTPat (opt_map_tail f xs)] =
  lemma_opt_map_acc f xs []

let rec lemma_index_put (#a:Type) (tree:index_tree a) (key:nat) (value:a) (query:nat)
  : Lemma (index_get (index_put tree key value) query ==
           (if query = key then Some value else index_get tree query))
          (decreases key) =
  if key = 0 || query = 0 then ()
  else
    let left, right =
      match tree with Empty -> Empty, Empty | Branch _ left right -> left, right
    in
    if key % 2 = query % 2 then
      lemma_index_put (if key % 2 = 1 then left else right)
        ((key - 1) / 2) value ((query - 1) / 2)
