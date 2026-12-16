module Z3.Seq.ScalarDispatch

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

open Z3.Ast.Syntax
module S = Z3.Seq.RewriteDispatch
module Q = Z3.Seq.Semantics
module W = Z3.Seq.Rewrites
module R = Z3.Seq.SelfReplacementLaws
module L = FStar.List.Tot
module V = Z3.Datatype.Value
module D = Z3.Ast.Scope

let rec lemma_length_sorts (xs:list expr)
  : Lemma (S.same_sorts S.int_sort (L.map length xs)) =
  match xs with [] -> () | _ :: rest -> lemma_length_sorts rest

let lemma_sum (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (xs:list expr)
  : Lemma (requires model v element integer boolean /\ S.same_sorts S.int_sort xs)
          (ensures integer (sum xs) == sum_values integer xs) =
  assert (integer (sum xs) == integer_meaning v integer (sum xs));
  match xs with [] -> () | [_] -> () | _ :: _ :: _ -> ()

let rec lemma_lengths (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (s:sort) (xs:list expr)
  : Lemma (requires model v element integer boolean /\ S.sequence_sort s /\ S.same_sorts s xs)
          (ensures Q.len (S.concat_values v xs) == sum_values integer (L.map length xs))
          (decreases xs) =
  match xs with
  | [] -> ()
  | x :: rest ->
    lemma_lengths v element integer boolean s rest;
    assert (integer (length x) == integer_meaning v integer (length x));
    W.lemma_len_concat (v x) (S.concat_values v rest)

let lemma_rewrite_integer (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (e out:expr)
  : Lemma (requires model v element integer boolean /\ rewrite_integer e == Some out)
          (ensures integer e == integer out) =
  assert (integer e == integer_meaning v integer e);
  assert (integer out == integer_meaning v integer out);
  match integer_view e with
  | Length x ->
    assert (v x == S.meaning (S.view x) v element integer);
    (match S.view x with
     | S.Concat xs ->
       lemma_lengths v element integer boolean (get_sort x) xs;
       lemma_length_sorts xs;
       lemma_sum v element integer boolean (L.map length xs)
     | S.Power y k ->
       assert (integer k == integer_meaning v integer k);
       assert (integer (length y) == integer_meaning v integer (length y));
       (match S.number k with Some n -> W.lemma_len_power (v y) n | _ -> ())
     | _ -> ())
  | _ -> ()

let lemma_rewrite_flattened_length (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (e out:expr)
  : Lemma (requires model v element integer boolean /\ rewrite_flattened_length e == Some out)
          (ensures get_sort e == S.int_sort /\ integer e == integer out) =
  assert (integer e == integer_meaning v integer e);
  match integer_view e with
  | Length x ->
    assert (v x == S.meaning (S.view x) v element integer);
    (match S.view x with
     | S.Concat xs ->
       S.lemma_flatten v element integer 512 xs;
       S.lemma_flatten_sorts (get_sort x) 512 xs;
       lemma_lengths v element integer boolean (get_sort x) (S.flatten 512 xs);
       lemma_length_sorts (S.flatten 512 xs);
       lemma_sum v element integer boolean (L.map length (S.flatten 512 xs))
     | _ -> ())
  | _ -> ()

let lemma_suffix_self (#a:eqtype) (s:Q.seq a)
  : Lemma (Q.is_suffix s s == true) =
  W.lemma_prefix_reflexive (Q.reverse s)

let lemma_reverse_empty (#a:eqtype) (s:Q.seq a)
  : Lemma ((Q.reverse s = []) == (s = [])) =
  match s with [] -> () | x :: rest ->
    W.lemma_len_concat (Q.reverse rest) [x]

let lemma_rewrite_boolean (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (e out:expr)
  : Lemma (requires model v element integer boolean /\ rewrite_boolean e == Some out)
          (ensures boolean e == boolean out) =
  assert (boolean e == boolean_meaning v boolean e);
  assert (boolean out == boolean_meaning v boolean out);
  match boolean_view e with
  | Contains x y ->
    assert (v x == S.meaning (S.view x) v element integer);
    assert (v y == S.meaning (S.view y) v element integer);
    Q.lemma_semantic_contains (v x) (v y);
    if S.view y = S.Empty then W.lemma_contains_empty_needle (v x)
    else if x = y then W.lemma_prefix_reflexive (v x)
    else if S.view x = S.Empty then W.lemma_contains_empty_haystack (v y)
    else (match S.view y with
      | S.Extract z i n -> W.lemma_contains_extract (v z) (integer i) (integer n)
      | _ -> ())
  | Prefix x y ->
    assert (v x == S.meaning (S.view x) v element integer);
    assert (v y == S.meaning (S.view y) v element integer);
    Q.lemma_semantic_prefix (v x) (v y);
    if S.view x = S.Empty then W.lemma_prefix_empty (v y)
    else if x = y then W.lemma_prefix_reflexive (v x)
    else if S.view y = S.Empty then W.lemma_prefix_of_empty (v x)
    else (match S.view x with
      | S.Replace a p _ -> R.lemma_boundaries (v a) (v p)
      | _ -> ())
  | Suffix x y ->
    assert (v x == S.meaning (S.view x) v element integer);
    assert (v y == S.meaning (S.view y) v element integer);
    Q.lemma_semantic_suffix (v x) (v y);
    if S.view x = S.Empty then W.lemma_suffix_empty (v y)
    else if x = y then lemma_suffix_self (v x)
    else if S.view y = S.Empty then (
      W.lemma_prefix_of_empty (Q.reverse (v x));
      lemma_reverse_empty (v x))
    else (match S.view x with
      | S.Replace a p _ -> R.lemma_boundaries (v a) (v p)
      | _ -> ())
  | _ -> ()

let lemma_rewrite (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (e out:expr)
  : Lemma (requires model v element integer boolean /\ rewrite e == Some out)
          (ensures (get_sort e == S.int_sort ==> integer e == integer out) /\
                   (get_sort e == bool_sort ==> boolean e == boolean out)) =
  if get_sort e = S.int_sort then lemma_rewrite_integer v element integer boolean e out
  else lemma_rewrite_boolean v element integer boolean e out

let lemma_check_scalar (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (x y:expr)
  : Lemma (requires model v element integer boolean /\ check x y)
          (ensures (get_sort x == S.int_sort ==> integer x == integer y) /\
                   (get_sort x == bool_sort ==> boolean x == boolean y)) =
  if base_check x y then (
    if rewrite x = Some y then lemma_rewrite v element integer boolean x y
    else if rewrite y = Some x then lemma_rewrite v element integer boolean y x
    else match rewrite x with
         | Some out -> lemma_rewrite v element integer boolean x out;
                       lemma_rewrite v element integer boolean y out
         | _ -> ())
  else if rewrite_flattened_length x = Some y then
    lemma_rewrite_flattened_length v element integer boolean x y
  else if rewrite_flattened_length y = Some x then
    lemma_rewrite_flattened_length v element integer boolean y x
  else match rewrite_flattened_length x with
       | Some out ->
         lemma_rewrite_flattened_length v element integer boolean x out;
         lemma_rewrite_flattened_length v element integer boolean y out
       | _ -> ()

let lemma_check (#a:eqtype) (#base:sort -> Type0) (sigma:V.signature)
    (i:V.interpretation base sigma) (rho:V.environment base sigma [])
    (sequence:expr -> GTot (Q.seq a)) (element:expr -> GTot a)
    (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (integer_project:(s:sort -> V.value base sigma s -> GTot int))
    (boolean_project:(s:sort -> V.value base sigma s -> GTot bool)) (x y:expr)
  : Lemma (requires check x y /\ model sequence element integer boolean /\
      (forall e. D.scoped [] e /\ get_sort e == S.int_sort ==>
        integer e == typed_integer sigma i rho integer_project e) /\
      (forall e. D.scoped [] e /\ get_sort e == bool_sort ==>
        boolean e == typed_boolean sigma i rho boolean_project e) /\
      (forall (s:sort) (u v:V.value base sigma s).
        s == S.int_sort /\ integer_project s u == integer_project s v ==> u == v) /\
      (forall (s:sort) (u v:V.value base sigma s).
        s == bool_sort /\ boolean_project s u == boolean_project s v ==> u == v))
    (ensures V.evaluate sigma i [] rho x == V.evaluate sigma i [] rho y) =
  lemma_check_scalar sequence element integer boolean x y
