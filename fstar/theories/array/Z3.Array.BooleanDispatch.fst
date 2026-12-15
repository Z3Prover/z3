module Z3.Array.BooleanDispatch

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

open Z3.Ast.Syntax
module L = FStar.List.Tot
module T = Z3.Bool.TruthTable

let lemma_trees (rho:expr -> GTot bool) (a b:T.formula expr)
  : Lemma (requires check_trees a b) (ensures T.geval rho a == T.geval rho b) =
  let support = L.append (T.support a) (T.support b) in
  T.lemma_unique_mem support;
  T.lemma_mem_append (T.support a) (T.support b);
  T.lemma_check_rows_sound_ghost (T.unique support) (fun _ -> false) rho a b

let lemma_check (m:model) (a b:expr) =
  if get_sort a = bool_array && get_sort b = bool_array then (
    let point (k:int) : Lemma (read m a k == read m b k) =
      lemma_trees (fun atom -> m.arrays atom k) (compile a) (compile b) in
    FStar.Classical.forall_intro point)
  else match predicate a, predicate b with
  | Some x, Some y ->
    let point (k:int) : Lemma (
      T.geval (fun atom -> m.arrays atom k) x == T.geval (fun atom -> m.arrays atom k) y) =
      lemma_trees (fun atom -> m.arrays atom k) x y in
    FStar.Classical.forall_intro point;
    assert ((forall (k:int). T.geval (fun atom -> m.arrays atom k) x) <==>
            (forall (k:int). T.geval (fun atom -> m.arrays atom k) y))
  | _, _ -> ()
