module Z3.Quantifier.Vacuity

open Z3.Ast.Syntax
module L = FStar.List.Tot

let rec lemma_erase_length (#a:Type) (n:nat) (xs:list a)
  : Lemma (requires n < L.length xs)
          (ensures L.length (erase n xs) + 1 == L.length xs)
          (decreases xs) =
  match xs with [] -> () | _ :: rest -> if n > 0 then lemma_erase_length (n - 1) rest

let rec lemma_erase_index (#a:Type) (n j:nat) (xs:list a)
  : Lemma (requires n < L.length xs /\ j < L.length xs /\ j <> n)
          (ensures
            (if j < n then j else j - 1) < L.length (erase n xs) /\
            L.index (erase n xs) (if j < n then j else j - 1) == L.index xs j)
          (decreases xs) =
  match xs with
  | [] -> ()
  | _ :: rest ->
    lemma_erase_length n xs;
    if n > 0 && j > 0 then lemma_erase_index (n - 1) (j - 1) rest

let rec lemma_insert_erase (#a:Type) (n:nat) (x:a) (xs:list a)
  : Lemma (requires n <= L.length xs)
          (ensures erase n (insert n x xs) == xs /\
                   L.length (insert n x xs) == L.length xs + 1)
          (decreases xs) =
  if n > 0 then
    match xs with [] -> () | _ :: rest -> lemma_insert_erase (n - 1) x rest

(* Failing at the removed variable is essential: lowering is a partial
   renaming, not substitution of an arbitrary value for a used binder. *)
let lemma_lower_sort (cutoff:nat) (e result:expr)
  : Lemma (requires lower cutoff e == Some result)
          (ensures get_sort e == get_sort result) =
  match e with Var _ _ | App _ _ | Quantifier _ _ _ _ -> ()
