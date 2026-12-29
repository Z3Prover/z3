module Z3.Array.RewriteDispatch

open Z3.Ast.Syntax
module R = Z3.Proof.Clause
module A = Z3.Array.Semantics

let lemma_shadow (a:A.arr int int) (i j v w x:int)
  : Lemma (A.store (A.store (A.store a i v) j w) i x ==
           A.store (A.store a j w) i x) =
  if i = j then (
    A.lemma_store_same_twice a i v w;
    A.lemma_store_same_twice a i w x)
  else (
    A.lemma_store_commute a i j v w;
    A.lemma_store_same_twice (A.store a j w) i v x)

let lemma_store_equality (a:A.arr int int) (i v:int)
  : Lemma ((A.store a i v == a) <==> (A.select a i == v)) =
  A.lemma_select_store_same a i v;
  if A.select a i = v then A.lemma_store_redundant a i

let lemma_distinct arrays value truth i j
  : Lemma (requires faithful arrays value truth /\ distinct i j)
          (ensures value i <> value j) =
  match view i, view j with
  | Integer _, Integer _ -> ()
  | _, _ -> ()

let lemma_read arrays value truth e r a i
  : Lemma (requires faithful arrays value truth /\ view e == Read a i /\
                    rewrite_read a i == Some r)
          (ensures get_sort e == get_sort r /\ value e == value r) =
  match view a with
  | Write base j v ->
    if i = j then A.lemma_select_store_same (arrays base) (value i) (value v)
    else if distinct i j then (
      lemma_distinct arrays value truth i j;
      assert (view (read base i) == Read base i);
      A.lemma_select_store_diff (arrays base) (value j) (value i) (value v))
    else (
      let condition = R.mk_eq_expr j i in
      assert (view condition == Equal j i);
      assert (view (read base i) == Read base i);
      assert (view r == Choose condition v (read base i));
      A.lemma_store_axiom2 (arrays base) (value j) (value i) (value v))
  | Constant v -> A.lemma_select_const #int (value v) (value i)
  | _ -> ()

let lemma_write arrays value truth e r a i v
  : Lemma (requires faithful arrays value truth /\ view e == Write a i v /\
                    rewrite_write a i v == Some r)
          (ensures get_sort e == get_sort r /\ arrays e == arrays r) =
  if view v = Read a i then A.lemma_store_redundant (arrays a) (value i)
  else match view a with
  | Constant w -> A.lemma_store_const_same #int (value w) (value i)
  | Write base j w ->
    if i = j then (
      assert (view r == Write base i v);
      A.lemma_store_same_twice (arrays base) (value i) (value w) (value v))
    else (match shadow_base base i with
    | Some original ->
      let inner = write original j w in
      assert (view inner == Write original j w);
      assert (view r == Write inner i v);
      (match view base with
       | Write _ _ old ->
         lemma_shadow (arrays original) (value i) (value j) (value old) (value w) (value v)
       | _ -> ())
    | _ ->
      lemma_distinct arrays value truth i j;
      let inner = write base i v in
      assert (view inner == Write base i v);
      assert (view r == Write inner j w);
      A.lemma_store_commute (arrays base) (value j) (value i) (value w) (value v))
  | _ -> ()

let lemma_equality arrays value truth e r a b
  : Lemma (requires faithful arrays value truth /\ view e == Equal a b /\
                    rewrite_equality a b == Some r)
          (ensures get_sort e == get_sort r /\ (truth e <==> truth r)) =
  match view a, view b with
  | Constant v, Constant w ->
    assert (view r == Equal v w);
    A.lemma_eq_const_const #int 0 (value v) (value w)
  | Write base i v, _ ->
    let selected = read base i in
    assert (view selected == Read base i);
    assert (view r == Equal selected v);
    lemma_store_equality (arrays base) (value i) (value v)
  | _, Write base i v ->
    let selected = read base i in
    assert (view selected == Read base i);
    assert (view r == Equal selected v);
    lemma_store_equality (arrays base) (value i) (value v)
  | _, _ -> ()

let lemma_rewrite arrays value truth e r =
  match view e with
  | Read a i -> lemma_read arrays value truth e r a i
  | Write a i v -> lemma_write arrays value truth e r a i v
  | Equal a b -> lemma_equality arrays value truth e r a b
  | _ -> ()

let lemma_matches arrays value truth a b
  : Lemma (requires faithful arrays value truth /\ matches a b /\ get_sort a == get_sort b)
          (ensures equivalent arrays value truth a b) =
  if a = b then () else
  match view a, view b with
  | Equal _ _, Equal _ _ -> ()
  | _, _ -> ()

let lemma_check arrays value truth a b =
  let forward = match rewrite a with Some r -> matches r b | None -> false in
  if forward then (
    let r = Some?.v (rewrite a) in
    lemma_rewrite arrays value truth a r;
    lemma_matches arrays value truth r b)
  else (
    let r = Some?.v (rewrite b) in
    lemma_rewrite arrays value truth b r;
    lemma_matches arrays value truth r a)
