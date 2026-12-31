module Z3.Util.ProofSet

open Z3.Proof.Index
module L = FStar.List.Tot

let lemma_insert (#a:eqtype) (hash:a -> nat) (value query:a) (s:set a)
  : Lemma (member hash query (insert hash value s) ==
           (query = value || member hash query s))
  = let bucket = match index_get s (key hash value) with Some xs -> xs | None -> [] in
    lemma_index_put s (key hash value) (value :: bucket) (key hash query);
    if key hash query = key hash value then
      (match index_get s (key hash value) with Some _ -> () | None -> ())
    else ()
