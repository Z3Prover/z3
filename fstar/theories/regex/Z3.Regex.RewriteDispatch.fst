module Z3.Regex.RewriteDispatch

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

open Z3.Ast.Syntax
module R = Z3.Regex.Semantics
module W = Z3.Regex.Rewrites
module V = Z3.Datatype.Value

let child_meanings (#a:eqtype) (v:expr -> GTot (R.lang a)) (e:expr) : GTot prop =
  match view e with
  | Complement x | Star x | Plus x | Option x -> v x == meaning (view x) v
  | Concat x y | Union x y | Inter x y | Diff x y | Xor x y ->
    v x == meaning (view x) v /\ v y == meaning (view y) v
  | _ -> True

let lemma_children (#a:eqtype) (v:expr -> GTot (R.lang a)) (e:expr)
  : Lemma (requires model v) (ensures child_meanings v e) = ()

let lemma_rewrite (#a:eqtype) (v:expr -> GTot (R.lang a)) (e out:expr)
  : Lemma (requires model v /\ rewrite e == Some out)
          (ensures R.equiv (v e) (v out)) =
  assert (v e == meaning (view e) v);
  assert (v out == meaning (view out) v);
  lemma_children v e;
  lemma_children v out;
  match view e with
  | Concat x y ->
    assert (v x == meaning (view x) v);
    assert (v y == meaning (view y) v);
    if view x = Empty then W.lemma_concat_empty_lang_l (v y)
    else if view y = Empty then W.lemma_concat_empty_lang_r (v x)
    else if view x = Epsilon then R.lemma_concat_unit_l (v y)
    else R.lemma_concat_unit_r (v x)
  | Star x ->
    assert (v x == meaning (view x) v);
    (match view x with
     | Empty -> W.lemma_re_star_empty #a
     | Full -> W.lemma_re_star_full #a
     | Epsilon -> W.lemma_re_star_epsilon #a
     | Star y -> W.lemma_re_star_star_idem (v y)
     | _ -> ())
  | Plus x ->
    assert (v x == meaning (view x) v);
    (match view x with
     | Empty -> W.lemma_re_plus_empty #a
     | Full -> W.lemma_re_plus_full #a
     | Epsilon -> W.lemma_re_plus_epsilon #a
     | Star y -> W.lemma_re_plus_star_idem (v y)
     | _ -> ())
  | Option x ->
    assert (v x == meaning (view x) v);
    (match view x with Star y -> W.lemma_re_union_star_epsilon (v y) | _ -> ())
  | _ -> ()

let lemma_check_language (#a:eqtype) (v:expr -> GTot (R.lang a)) (x y:expr)
  : Lemma (requires model v /\ check x y)
          (ensures R.equiv (v x) (v y)) =
  if rewrite x = Some y then lemma_rewrite v x y else lemma_rewrite v y x

let lemma_check (#a:eqtype) (#base:sort -> Type0) (sigma:V.signature)
    (i:V.interpretation base sigma) (rho:V.environment base sigma [])
    (project:(s:sort -> V.value base sigma s -> GTot (R.lang a))) (x y:expr)
  : Lemma (requires check x y /\ model (typed_language sigma i rho project) /\
      (forall (s:sort) (u v:V.value base sigma s).
        regex_sort s /\ R.equiv (project s u) (project s v) ==> u == v))
    (ensures V.evaluate sigma i [] rho x == V.evaluate sigma i [] rho y) =
  lemma_check_language (typed_language sigma i rho project) x y
