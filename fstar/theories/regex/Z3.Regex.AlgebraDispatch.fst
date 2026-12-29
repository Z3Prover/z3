module Z3.Regex.AlgebraDispatch

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

open Z3.Ast.Syntax
module S = Z3.Regex.RewriteDispatch
module R = Z3.Regex.Semantics
module W = Z3.Regex.Rewrites
module V = Z3.Datatype.Value

let lemma_full_right (#a:eqtype) (l:R.lang a)
  : Lemma (R.equiv (R.re_concat (R.re_concat l R.re_full) R.re_full)
                   (R.re_concat l R.re_full)) =
  R.lemma_concat_assoc_lang l R.re_full R.re_full;
  W.lemma_concat_full_full #a;
  W.lemma_concat_congr l (R.re_concat R.re_full R.re_full) l R.re_full

let lemma_full_left (#a:eqtype) (l:R.lang a)
  : Lemma (R.equiv (R.re_concat R.re_full (R.re_concat R.re_full l))
                   (R.re_concat R.re_full l)) =
  R.lemma_concat_assoc_lang R.re_full R.re_full l;
  W.lemma_concat_full_full #a;
  W.lemma_concat_congr (R.re_concat R.re_full R.re_full) l R.re_full l

let lemma_star_right (#a:eqtype) (l m:R.lang a)
  : Lemma (R.equiv (R.re_concat (R.re_star l) (R.re_concat (R.re_star l) m))
                   (R.re_concat (R.re_star l) m)) =
  R.lemma_concat_assoc_lang (R.re_star l) (R.re_star l) m;
  W.lemma_concat_star_star_self l;
  W.lemma_concat_congr (R.re_concat (R.re_star l) (R.re_star l)) m (R.re_star l) m

let lemma_allchar_full (#a:eqtype)
  : Lemma (R.equiv (R.re_concat (R.re_allchar #a) R.re_full)
                   (R.re_plus R.re_allchar)) =
  W.lemma_re_star_allchar #a;
  W.lemma_concat_congr #a R.re_allchar R.re_full R.re_allchar (R.re_star R.re_allchar);
  R.lemma_plus_is_concat_star (R.re_allchar #a)

let lemma_node (#a:eqtype) (v:expr -> GTot (R.lang a)) (e:expr)
  : Lemma (requires model v)
          (ensures v e == S.meaning (S.view e) v /\
                   (allchar e ==> v e == R.re_allchar)) = ()

let lemma_union_merge (#a:eqtype) (l m n:R.lang a)
  : Lemma (R.equiv (R.re_union (R.re_union l m) (R.re_union m n))
                   (R.re_union l (R.re_union m n))) = ()

let lemma_rewrite (#a:eqtype) (v:expr -> GTot (R.lang a)) (e out:expr)
  : Lemma (requires model v /\ rewrite e == Some out)
          (ensures R.equiv (v e) (v out)) =
  lemma_node v e;
  lemma_node v out;
  match S.view e with
  | S.Concat x y ->
    lemma_node v x;
    lemma_node v y;
    if S.view x = S.Full && S.view y = S.Full then W.lemma_concat_full_full #a
    else if allchar x && S.view y = S.Full then lemma_allchar_full #a
    else (match S.view x, S.view y with
      | S.Full, S.Concat a b ->
        lemma_node v a;
        lemma_full_left (v b)
      | S.Concat a b, _ ->
        lemma_node v b;
        if S.view b = S.Full && S.view y = S.Full then lemma_full_right (v a)
        else R.lemma_concat_assoc_lang (v a) (v b) (v y)
      | S.Star a, _ ->
        if x = y then W.lemma_concat_star_star_self (v a)
        else if y = a then W.lemma_concat_star_self_comm (v a)
        else (match S.view y with
          | S.Concat b c -> lemma_star_right (v a) (v c)
          | _ -> ())
      | _, _ -> ())
  | S.Star x ->
    lemma_node v x;
    W.lemma_re_star_allchar #a
  | S.Plus x ->
    lemma_node v x;
    (match S.view x with S.Plus y -> W.lemma_re_plus_plus_idem (v y) | _ -> ())
  | S.Union x y ->
    lemma_node v x;
    lemma_node v y;
    (match S.view x, S.view y with
     | S.Union a b, S.Union c d ->
       if b = c then (
         lemma_node v (union b d);
         lemma_union_merge (v a) (v b) (v d))
       else ()
     | _, _ -> ())
  | _ -> ()

let lemma_check_language (#a:eqtype) (v:expr -> GTot (R.lang a)) (x y:expr)
  : Lemma (requires model v /\ check x y)
          (ensures R.equiv (v x) (v y)) =
  if rewrite x = Some y then lemma_rewrite v x y else lemma_rewrite v y x

let lemma_check (#a:eqtype) (#base:sort -> Type0) (sigma:V.signature)
    (i:V.interpretation base sigma) (rho:V.environment base sigma [])
    (project:(s:sort -> V.value base sigma s -> GTot (R.lang a))) (x y:expr)
  : Lemma (requires check x y /\ model (S.typed_language sigma i rho project) /\
      (forall (s:sort) (u v:V.value base sigma s).
        S.regex_sort s /\ R.equiv (project s u) (project s v) ==> u == v))
    (ensures V.evaluate sigma i [] rho x == V.evaluate sigma i [] rho y) =
  lemma_check_language (S.typed_language sigma i rho project) x y
