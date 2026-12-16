module Z3.Regex.ClosureDispatch

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

open Z3.Ast.Syntax
module S = Z3.Regex.RewriteDispatch
module H = Z3.Regex.ReverseDispatch
module R = Z3.Regex.Semantics
module W = Z3.Regex.Rewrites
module N = Z3.Regex.ClosureLaws

let lemma_models (#a:eqtype) (v:expr -> GTot (R.lang a)) (boolean:expr -> GTot bool)
    (predicate:expr -> a -> bool) (e:expr)
  : Lemma (requires H.model v boolean predicate)
    (ensures S.model v /\ v e == S.meaning (S.view e) v /\
      v e == H.meaning v boolean predicate e) = ()

let lemma_full_star (#a:eqtype) (v:expr -> GTot (R.lang a)) (boolean:expr -> GTot bool)
    (predicate:expr -> a -> bool) (e:expr)
  : Lemma (requires H.model v boolean predicate /\ full_star e)
          (ensures R.equiv (R.re_star (v e)) R.re_full) =
  lemma_models v boolean predicate e;
  if H.view e = H.AllChar then W.lemma_re_star_allchar #a
  else W.lemma_re_star_full #a

let lemma_nested_star_union (#a:eqtype) (l k m:R.lang a)
  : Lemma (R.equiv
      (R.re_star (R.re_union (R.re_union (R.re_star l) k) (R.re_plus m)))
      (R.re_star (R.re_union (R.re_union l k) m))) =
  let start = R.re_union (R.re_union (R.re_star l) k) (R.re_plus m) in
  let regrouped = R.re_union (R.re_star l) (R.re_union k (R.re_plus m)) in
  assert (R.equiv start regrouped);
  N.lemma_star_congr start regrouped;
  W.lemma_re_star_union_star_absorb l (R.re_union k (R.re_plus m));
  let middle = R.re_union l (R.re_union k (R.re_plus m)) in
  let swapped = R.re_union (R.re_plus m) (R.re_union l k) in
  assert (R.equiv middle swapped);
  N.lemma_star_congr middle swapped;
  N.lemma_star_union_plus m (R.re_union l k);
  R.lemma_union_comm m (R.re_union l k);
  N.lemma_star_congr (R.re_union m (R.re_union l k)) (R.re_union (R.re_union l k) m)

let lemma_rewrite (#a:eqtype) (v:expr -> GTot (R.lang a)) (boolean:expr -> GTot bool)
    (predicate:expr -> a -> bool) (e out:expr) =
  lemma_models v boolean predicate e;
  lemma_models v boolean predicate out;
  match S.view e with
  | S.Star x ->
    lemma_models v boolean predicate x;
    if H.view x = H.AllChar then W.lemma_re_star_allchar #a
    else (match H.view x with
    | H.Conditional _ a b ->
      if full_star a && full_star b then (
        lemma_full_star v boolean predicate a;
        lemma_full_star v boolean predicate b)
      else (
        lemma_models v boolean predicate (H.star a);
        lemma_models v boolean predicate (H.star b))
    | _ ->
      (match S.view x with
       | S.Plus body ->
         lemma_models v boolean predicate body;
         W.lemma_re_star_plus_idem (v body);
         if H.view body = H.AllChar then W.lemma_re_star_allchar #a
       | S.Union a b ->
         lemma_models v boolean predicate a;
         lemma_models v boolean predicate b;
         (match S.view a with
          | S.Epsilon -> W.lemma_re_star_union_epsilon (v b)
          | S.Star body ->
            lemma_models v boolean predicate (union body b);
            W.lemma_re_star_union_star_absorb (v body) (v b)
          | S.Plus body ->
            lemma_models v boolean predicate (union body b);
            N.lemma_star_union_plus (v body) (v b)
          | S.Union u q ->
            lemma_models v boolean predicate u;
            lemma_models v boolean predicate q;
            (match S.view u,S.view b with
             | S.Star first,S.Plus last ->
               lemma_models v boolean predicate (union first q);
               lemma_models v boolean predicate (union (union first q) last);
               lemma_nested_star_union (v first) (v q) (v last)
             | _,_ -> ())
          | _ -> ())
       | S.Concat a b ->
         lemma_models v boolean predicate a;
         lemma_models v boolean predicate b;
         if S.view a = S.Full then (
           lemma_models v boolean predicate (S.epsilon_expr (get_sort e));
           N.lemma_star_full_prefix (v b))
         else (match S.view a, S.view b with
               | S.Star first, S.Star last ->
                 lemma_models v boolean predicate (union first last);
                 W.lemma_re_star_concat_star_star (v first) (v last)
               | _, _ -> ())
       | _ -> ()))
  | S.Plus x ->
    lemma_models v boolean predicate x;
    (match S.view x with S.Plus body -> W.lemma_re_plus_plus_idem (v body) | _ -> ())
  | _ -> ()

let lemma_check_language (#a:eqtype) (v:expr -> GTot (R.lang a)) (boolean:expr -> GTot bool)
    (predicate:expr -> a -> bool) (x y:expr) =
  if rewrite x = Some y then lemma_rewrite v boolean predicate x y
  else lemma_rewrite v boolean predicate y x

let lemma_check (#a:eqtype) (#base:sort -> Type0) (sigma:Z3.Datatype.Value.signature)
    (i:Z3.Datatype.Value.interpretation base sigma)
    (rho:Z3.Datatype.Value.environment base sigma [])
    (project:(s:sort -> Z3.Datatype.Value.value base sigma s -> GTot (R.lang a)))
    (boolean:expr -> GTot bool) (predicate:expr -> a -> bool) (x y:expr) =
  lemma_check_language (S.typed_language sigma i rho project) boolean predicate x y
