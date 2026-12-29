module Z3.Regex.ReverseDispatch

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

open Z3.Ast.Syntax
module S = Z3.Regex.RewriteDispatch
module R = Z3.Regex.Semantics
module W = Z3.Regex.Rewrites
module Q = Z3.Seq.Semantics
module C = FStar.Classical

let lemma_models (#a:eqtype) (v:expr -> GTot (R.lang a)) (boolean:expr -> GTot bool)
    (predicate:expr -> a -> bool) (e:expr)
  : Lemma (requires model v boolean predicate)
    (ensures S.model v /\ v e == S.meaning (S.view e) v /\
      v e == meaning v boolean predicate e) = ()

let lemma_class (#a:eqtype) (p:a -> bool)
  : Lemma (R.equiv (R.re_reverse (R.re_of_pred p)) (R.re_of_pred p)) =
  let fwd (w:Q.seq a)
    : Lemma (requires R.mem w (R.re_reverse (R.re_of_pred p)))
            (ensures R.mem w (R.re_of_pred p)) =
    R.lemma_reverse_reverse w;
    match Q.reverse w with [_] -> () | _ -> ()
  in
  let bwd (w:Q.seq a)
    : Lemma (requires R.mem w (R.re_of_pred p))
            (ensures R.mem w (R.re_reverse (R.re_of_pred p))) =
    match w with [_] -> () | _ -> ()
  in
  let proof (w:Q.seq a)
    : Lemma (R.mem w (R.re_reverse (R.re_of_pred p)) <==> R.mem w (R.re_of_pred p)) =
    C.move_requires fwd w;
    C.move_requires bwd w
  in C.forall_intro proof

let lemma_epsilon (#a:eqtype) ()
  : Lemma (R.equiv (R.re_reverse (R.re_to_re #a [])) (R.re_to_re [])) =
  let proof (w:Q.seq a)
    : Lemma (R.mem w (R.re_reverse (R.re_to_re [])) <==> R.mem w (R.re_to_re [])) =
    R.lemma_reverse_reverse w
  in C.forall_intro proof

let rec lemma_atomic (#a:eqtype) (v:expr -> GTot (R.lang a)) (boolean:expr -> GTot bool)
    (predicate:expr -> a -> bool) (e:expr)
  : Lemma (requires model v boolean predicate /\ S.regex_sort (get_sort e))
          (ensures get_sort (atomic e) == get_sort e /\
            R.equiv (v (atomic e)) (R.re_reverse (v e))) (decreases e) =
  lemma_models v boolean predicate e;
  lemma_models v boolean predicate (atomic e);
  match e with
  | App _ [x] ->
    if view e = Reverse x then (
      lemma_models v boolean predicate x;
      R.lemma_reverse_reverse_lang (v x))
    else if S.view e = S.Complement x then (
      lemma_models v boolean predicate x;
      lemma_atomic v boolean predicate x;
      W.lemma_reverse_complement (v x))
    else if S.view e = S.Epsilon then lemma_epsilon #a ()
  | _ ->
    (match view e with
     | CharacterClass -> lemma_class (predicate e)
     | AllChar -> lemma_class #a (fun _ -> true)
     | _ -> ())

let lemma_rewrite (#a:eqtype) (v:expr -> GTot (R.lang a)) (boolean:expr -> GTot bool)
    (predicate:expr -> a -> bool) (e out:expr) =
  lemma_models v boolean predicate e;
  lemma_models v boolean predicate out;
  match view e with
  | Reverse x ->
    lemma_models v boolean predicate x;
    (match S.view x with
     | S.Concat a b ->
       lemma_atomic v boolean predicate a;
       lemma_atomic v boolean predicate b;
       W.lemma_concat_congr (v (atomic b)) (v (atomic a))
         (R.re_reverse (v b)) (R.re_reverse (v a));
       R.lemma_reverse_concat_lang (v a) (v b)
     | S.Star a ->
       lemma_models v boolean predicate (reverse_expr a);
       W.lemma_reverse_star (v a)
     | S.Plus a ->
       lemma_models v boolean predicate (reverse_expr a);
       W.lemma_reverse_plus (v a)
     | S.Option a ->
       lemma_models v boolean predicate (reverse_expr a);
       W.lemma_reverse_opt (v a)
     | S.Union a b | S.Inter a b | S.Diff a b | S.Xor a b ->
       lemma_atomic v boolean predicate a;
       lemma_atomic v boolean predicate b
     | _ ->
       (match view x with
        | Conditional _ a b ->
          lemma_atomic v boolean predicate a;
          lemma_atomic v boolean predicate b
        | _ -> lemma_atomic v boolean predicate x))
  | _ ->
    (match S.view e with
     | S.Plus x ->
       lemma_models v boolean predicate (star x);
       R.lemma_plus_is_concat_star (v x)
     | S.Option _ -> lemma_models v boolean predicate (S.epsilon_expr (get_sort e))
     | _ -> ())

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
