module Z3.FiniteSet.ExtendedDispatch

open Z3.Ast.Syntax
module R = Z3.Proof.Clause
module F = Z3.FiniteSet.Semantics
module C = FStar.FiniteSet.Base

#set-options "--fuel 4 --ifuel 1 --z3rlimit 50"

let rec lemma_finite_range (lo:int) (count:nat)
  : Lemma (ensures C.cardinality (finite_range lo count) == count /\
                   (forall x. C.mem x (finite_range lo count) <==> lo <= x /\ x < lo + count))
          (decreases count) =
  C.all_finite_set_facts_lemma ();
  if count = 0 then ()
  else (
    lemma_finite_range (lo + 1) (count - 1);
    let rest = finite_range (lo + 1) (count - 1) in
    assert (not (C.mem lo rest));
    assert (C.cardinality (C.insert lo rest) == count);
    let point (x:int)
      : Lemma (C.mem x (finite_range lo count) <==> lo <= x /\ x < lo + count) = () in
    FStar.Classical.forall_intro point)

let lemma_finite_equal (m:model) (s:expr) (v:C.set int)
  : Lemma (requires faithful m /\ get_sort s == set_sort /\
                    (forall x. C.mem x v <==> F.mem (m.sets s) x))
          (ensures m.finite s == v) =
  C.all_finite_set_facts_lemma ();
  assert (C.equal (m.finite s) v)

let lemma_size (m:model) (s:expr)
  : Lemma (requires faithful m /\ get_sort s == set_sort)
          (ensures
            (view s == Empty ==> C.cardinality (m.finite s) == 0) /\
            (forall x. view s == Singleton x ==> C.cardinality (m.finite s) == 1) /\
            (forall lo hi. view s == Range lo hi ==>
              C.cardinality (m.finite s) ==
                (if m.value lo <= m.value hi then m.value hi - m.value lo + 1 else 0))) =
  C.all_finite_set_facts_lemma ();
  match view s with
  | Empty ->
    lemma_finite_equal m s C.emptyset
  | Singleton x ->
    lemma_finite_equal m s (C.singleton (m.value x))
  | Range lo hi ->
    let low, high = m.value lo, m.value hi in
    let count = if low <= high then high - low + 1 else 0 in
    lemma_finite_range low count;
    let point (x:int)
      : Lemma (C.mem x (finite_range low count) <==> F.mem (m.sets s) x) =
      F.lemma_in_range low high x in
    FStar.Classical.forall_intro point;
    lemma_finite_equal m s (finite_range low count)
  | _ -> ()

let lemma_intersection (m:model) (e r x y:expr)
  : Lemma (requires faithful m /\ view e == Intersect x y /\ rewrite e == Some r)
          (ensures get_sort e == get_sort r /\ equivalent m e r) =
  match view x, view y with
  | Range a b, Range c d ->
    F.lemma_intersect_ranges (m.value a) (m.value b) (m.value c) (m.value d)
  | _, _ -> ()

let lemma_member (m:model) (e r x s:expr)
  : Lemma (requires faithful m /\ view e == Member x s /\ rewrite e == Some r)
          (ensures get_sort e == get_sort r /\ equivalent m e r) =
  match view s with
  | Range lo hi -> F.lemma_in_range (m.value lo) (m.value hi) (m.value x)
  | _ -> ()

let lemma_size_rewrite (m:model) (e r s:expr)
  : Lemma (requires faithful m /\ view e == Size s /\ rewrite e == Some r)
          (ensures get_sort e == get_sort r /\ equivalent m e r) =
  lemma_size m s

let lemma_map (m:model) (e r f s:expr)
  : Lemma (requires faithful m /\ view e == Map f s /\ rewrite e == Some r)
          (ensures get_sort e == get_sort r /\ equivalent m e r) =
  match view s with
  | Empty -> F.lemma_map_empty (m.functions f)
  | Singleton x -> F.lemma_map_singleton (m.functions f) (m.value x)
  | Union a b -> F.lemma_map_union (m.functions f) (m.sets a) (m.sets b)
  | _ -> ()

let lemma_filter (m:model) (e r p s:expr)
  : Lemma (requires faithful m /\ view e == Filter p s /\ rewrite e == Some r)
          (ensures get_sort e == get_sort r /\ equivalent m e r) =
  match view s with
  | Empty -> F.lemma_filter_empty (m.predicates p)
  | Singleton x -> F.lemma_filter_singleton (m.predicates p) (m.value x)
  | Union a b -> F.lemma_filter_union (m.predicates p) (m.sets a) (m.sets b)
  | Intersect a b -> F.lemma_filter_intersect (m.predicates p) (m.sets a) (m.sets b)
  | Difference a b -> F.lemma_filter_difference (m.predicates p) (m.sets a) (m.sets b)
  | _ -> ()

let lemma_equality (m:model) (e r a b:expr)
  : Lemma (requires faithful m /\ view e == Equal a b /\ rewrite e == Some r)
          (ensures get_sort e == get_sort r /\ equivalent m e r) =
  match view a, view b with
  | Singleton x, Singleton y ->
    F.lemma_in_singleton (m.value x) (m.value x);
    F.lemma_in_singleton (m.value x) (m.value y)
  | _, _ -> ()

let lemma_rewrite_shape (e r:expr)
  : Lemma (requires rewrite e == Some r)
          (ensures (match view e with
                   | Intersect _ _ | Member _ _ | Size _ | Map _ _ | Filter _ _ | Equal _ _ -> True
                   | _ -> False)) = ()

#push-options "--fuel 0 --ifuel 0"
let lemma_rewrite m e r =
  lemma_rewrite_shape e r;
  match view e with
  | Intersect x y -> lemma_intersection m e r x y
  | Member x s -> lemma_member m e r x s
  | Size s -> lemma_size_rewrite m e r s
  | Map f s -> lemma_map m e r f s
  | Filter p s -> lemma_filter m e r p s
  | Equal a b -> lemma_equality m e r a b
  | _ -> ()
#pop-options

let lemma_matches (m:model) (a b:expr)
  : Lemma (requires faithful m /\ matches a b /\ get_sort a == get_sort b)
          (ensures equivalent m a b) =
  if a = b then ()
  else match view a, view b with
       | Empty, Empty -> ()
       | Equal _ _, Equal _ _ -> ()
       | _, _ -> ()

let lemma_check m a b =
  let forward = match rewrite a with Some r -> matches r b | None -> false in
  if forward then (
    let r = Some?.v (rewrite a) in
    lemma_rewrite m a r;
    lemma_matches m r b)
  else (
    let r = Some?.v (rewrite b) in
    lemma_rewrite m b r;
    lemma_matches m r a)
