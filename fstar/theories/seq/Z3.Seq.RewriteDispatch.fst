module Z3.Seq.RewriteDispatch

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

open Z3.Ast.Syntax
module Q = Z3.Seq.Semantics
module W = Z3.Seq.Rewrites
module V = Z3.Datatype.Value
module L = FStar.List.Tot

let rec lemma_values_append (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (xs ys:list expr)
  : Lemma (concat_values v (L.append xs ys) ==
           Q.concat (concat_values v xs) (concat_values v ys)) =
  match xs with
  | [] -> ()
  | x :: rest ->
    lemma_values_append v rest ys;
    W.lemma_concat_assoc (v x) (concat_values v rest) (concat_values v ys)

let rec lemma_sorts_append (s:sort) (xs ys:list expr)
  : Lemma (requires same_sorts s xs /\ same_sorts s ys)
          (ensures same_sorts s (L.append xs ys)) =
  match xs with [] -> () | _ :: rest -> lemma_sorts_append s rest ys

let rec lemma_flatten (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (fuel:nat) (xs:list expr)
  : Lemma (requires model v element integer)
          (ensures concat_values v xs == concat_values v (flatten fuel xs))
          (decreases %[fuel; xs]) =
  match xs with
  | [] -> ()
  | x :: rest ->
    lemma_flatten v element integer fuel rest;
    assert (v x == meaning (view x) v element integer);
    let head = match view x with
      | Empty -> []
      | Concat ys ->
        if fuel = 0 then [x]
        else (lemma_flatten v element integer (fuel - 1) ys; flatten (fuel - 1) ys)
      | _ -> [x] in
    W.lemma_concat_empty_r (v x);
    lemma_values_append v head (flatten fuel rest)

let rec lemma_flatten_sorts (s:sort) (fuel:nat) (xs:list expr)
  : Lemma (requires same_sorts s xs)
          (ensures same_sorts s (flatten fuel xs))
          (decreases %[fuel; xs]) =
  match xs with
  | [] -> ()
  | x :: rest ->
    lemma_flatten_sorts s fuel rest;
    let head = match view x with
      | Empty -> []
      | Concat ys ->
        if fuel = 0 then [x]
        else (lemma_flatten_sorts s (fuel - 1) ys; flatten (fuel - 1) ys)
      | _ -> [x] in
    lemma_sorts_append s head (flatten fuel rest)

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

let rec lemma_power_empty (#a:eqtype) (n:nat)
  : Lemma (Q.power_nat ([] <: Q.seq a) n == []) =
  if n > 0 then lemma_power_empty #a (n - 1)

let rec lemma_repeat (#a:eqtype) (v:expr -> GTot (Q.seq a)) (x:expr) (n:nat)
  : Lemma (concat_values v (repeat_expr x n) == Q.power_nat (v x) n) =
  if n > 0 then lemma_repeat v x (n - 1)

let rec lemma_repeat_sorts (x:expr) (n:nat)
  : Lemma (same_sorts (get_sort x) (repeat_expr x n)) =
  if n > 0 then lemma_repeat_sorts x (n - 1)

let lemma_expand (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (s:sort) (x n out:expr)
  : Lemma (requires model v element integer /\ sequence_sort s /\ get_sort x == s /\
                    expand_power s x n == Some out)
          (ensures Q.power (v x) (integer n) == v out) =
  assert (integer n == integer_meaning v integer n);
  match number n with
  | Some k ->
    lemma_repeat_sorts x k;
    lemma_repeat v x k;
    lemma_concat v element integer s (repeat_expr x k)
  | _ -> ()

let rec lemma_drop_all (#a:eqtype) (s:Q.seq a)
  : Lemma (Q.drop s (Q.len s) == []) =
  match s with [] -> () | _ :: rest -> lemma_drop_all rest

let lemma_replace_self (#a:eqtype) (s r:Q.seq a)
  : Lemma (Q.replace s s r == r) =
  W.lemma_prefix_reflexive s;
  lemma_drop_all s;
  W.lemma_concat_empty_r r

let lemma_rewrite (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (e out:expr)
  : Lemma (requires model v element integer /\ rewrite e == Some out)
          (ensures v e == v out) =
  assert (v e == meaning (view e) v element integer);
  assert (v out == meaning (view out) v element integer);
  match view e with
  | Concat xs ->
    lemma_flatten v element integer 512 xs;
    lemma_flatten_sorts (get_sort e) 512 xs;
    lemma_concat v element integer (get_sort e) (flatten 512 xs)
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
  | Power x n ->
    assert (v x == meaning (view x) v element integer);
    assert (integer n == integer_meaning v integer n);
    if view x = Empty then
      (if integer n > 0 then lemma_power_empty #a (integer n))
    else if nonpositive n then W.lemma_power_nonpos (v x) (integer n)
    else if number n = Some 1 then W.lemma_power_one (v x)
    else (match view x with
      | Power y k ->
        if positive k && positive n then (
          assert (integer k == integer_meaning v integer k);
          let product = multiply_expr k n in
          assert (integer product == integer_meaning v integer product);
          W.lemma_power_mul (v y) (integer k) (integer n))
        else lemma_expand v element integer (get_sort e) x n out
      | _ -> lemma_expand v element integer (get_sort e) x n out)
  | Replace x p r ->
    assert (v x == meaning (view x) v element integer);
    assert (v p == meaning (view p) v element integer);
    assert (v r == meaning (view r) v element integer);
    Q.lemma_semantic_replace (v x) (v p) (v r);
    if p = r then W.lemma_replace_eq (v x) (v p)
    else if x = p then lemma_replace_self (v x) (v r)
    else if view p = Empty then (
      W.lemma_replace_empty_pat (v x) (v r);
      W.lemma_concat_empty_r (v x);
      lemma_concat v element integer (get_sort e) [r; x])
    else ()
  | _ -> ()

let lemma_check_sequence (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (x y:expr)
  : Lemma (requires model v element integer /\ check x y)
          (ensures v x == v y) =
  if rewrite x = Some y then lemma_rewrite v element integer x y
  else if rewrite y = Some x then lemma_rewrite v element integer y x
  else match rewrite x with
       | Some out -> lemma_rewrite v element integer x out; lemma_rewrite v element integer y out
       | _ -> ()

let lemma_check (#a:eqtype) (#base:sort -> Type0) (sigma:V.signature)
    (i:V.interpretation base sigma) (rho:V.environment base sigma [])
    (project:(s:sort -> V.value base sigma s -> GTot (Q.seq a)))
    (element:expr -> GTot a) (integer:expr -> GTot int) (x y:expr)
  : Lemma (requires check x y /\ model (typed_sequence sigma i rho project) element integer /\
      (forall (s:sort) (u v:V.value base sigma s).
        sequence_sort s /\ project s u == project s v ==> u == v))
    (ensures V.evaluate sigma i [] rho x == V.evaluate sigma i [] rho y) =
  lemma_check_sequence (typed_sequence sigma i rho project) element integer x y
