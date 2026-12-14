module Z3.Seq.RewriteDispatch

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

open Z3.Ast.Syntax
module Q = Z3.Seq.Semantics
module W = Z3.Seq.Rewrites
module V = Z3.Datatype.Value

let rec lemma_strip (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (xs:list expr)
  : Lemma (requires model v element integer)
          (ensures concat_values v xs == concat_values v (strip_empty xs))
          (decreases xs) =
  match xs with
  | [] -> ()
  | x :: rest ->
    lemma_strip v element integer rest;
    assert (v x == meaning (view x) v element integer)

let rec lemma_strip_sorts (s:sort) (xs:list expr)
  : Lemma (requires same_sorts s xs) (ensures same_sorts s (strip_empty xs))
          (decreases xs) =
  match xs with [] -> () | _ :: rest -> lemma_strip_sorts s rest

let lemma_concat (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (s:sort) (xs:list expr)
  : Lemma (requires model v element integer /\ sequence_sort s /\ same_sorts s xs)
          (ensures v (concat_expr s xs) == concat_values v xs) =
  let out = concat_expr s xs in
  assert (v out == meaning (view out) v element integer);
  match xs with
  | [] -> ()
  | [x] -> W.lemma_concat_empty_r (v x)
  | _ :: _ :: _ -> ()

let lemma_at_at (#a:eqtype) (s:Q.seq a) (i j:int)
  : Lemma (requires j >= 0)
          (ensures Q.at (Q.at s i) j == (if j = 0 then Q.at s i else [])) =
  if i < 0 || i >= Q.len s then () else ()

let lemma_extract_at (#a:eqtype) (s:Q.seq a) (i:int)
  : Lemma (Q.extract s i 1 == Q.at s i) =
  if i < 0 then ()
  else if i >= Q.len s then W.lemma_extract_pos_ge_len s i 1
  else W.lemma_extract_len1_is_at s i

let lemma_rewrite (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (e out:expr)
  : Lemma (requires model v element integer /\ rewrite e == Some out)
          (ensures v e == v out) =
  assert (v e == meaning (view e) v element integer);
  assert (v out == meaning (view out) v element integer);
  match view e with
  | Concat xs ->
    lemma_strip v element integer xs;
    lemma_strip_sorts (get_sort e) xs;
    lemma_concat v element integer (get_sort e) (strip_empty xs)
  | Extract x i n ->
    assert (v x == meaning (view x) v element integer);
    assert (integer i == integer_meaning v integer i);
    assert (integer n == integer_meaning v integer n);
    if zero i && length_of n x then W.lemma_extract_full (v x)
    else if number n = Some 1 then lemma_extract_at (v x) (integer i)
    else (match view x with Unit _ -> () | _ -> ())
  | At x i ->
    assert (v x == meaning (view x) v element integer);
    assert (integer i == integer_meaning v integer i);
    (match view x with
     | At y j -> if integer i >= 0 then lemma_at_at (v y) (integer j) (integer i)
     | _ -> ())
  | _ -> ()

let lemma_check_sequence (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (x y:expr)
  : Lemma (requires model v element integer /\ check x y)
          (ensures v x == v y) =
  if rewrite x = Some y then lemma_rewrite v element integer x y
  else lemma_rewrite v element integer y x

let lemma_check (#a:eqtype) (#base:sort -> Type0) (sigma:V.signature)
    (i:V.interpretation base sigma) (rho:V.environment base sigma [])
    (project:(s:sort -> V.value base sigma s -> GTot (Q.seq a)))
    (element:expr -> GTot a) (integer:expr -> GTot int) (x y:expr)
  : Lemma (requires check x y /\ model (typed_sequence sigma i rho project) element integer /\
      (forall (s:sort) (u v:V.value base sigma s).
        sequence_sort s /\ project s u == project s v ==> u == v))
    (ensures V.evaluate sigma i [] rho x == V.evaluate sigma i [] rho y) =
  lemma_check_sequence (typed_sequence sigma i rho project) element integer x y
