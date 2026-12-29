module Z3.Regex.LoopDispatch

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

open Z3.Ast.Syntax
module S = Z3.Regex.RewriteDispatch
module R = Z3.Regex.Semantics
module W = Z3.Regex.Rewrites
module N = Z3.Regex.LoopLaws
module H = Z3.Regex.ReverseDispatch

let lemma_models (#a:eqtype) (v:expr -> GTot (R.lang a)) (e:expr)
  : Lemma (requires model v)
          (ensures S.model v /\ v e == S.meaning (S.view e) v /\ v e == meaning v e) = ()

let lemma_rewrite (#a:eqtype) (v:expr -> GTot (R.lang a)) (e out:expr) =
  lemma_models v e;
  lemma_models v out;
  match view e with
  | Bounded x lo hi ->
    lemma_models v x;
    if lo > hi then W.lemma_loop_empty_inverted (v x) lo hi
    else if lo = 0 && hi = 0 then W.lemma_loop_0_0 (v x)
    else if lo = 1 && hi = 1 then W.lemma_loop_1_1 (v x)
    else if S.view x = S.Empty then N.lemma_loop_empty #a lo hi
    else
      (match view x with
       | Bounded y m n -> lemma_models v y; N.lemma_exact_product (v y) m lo
       | _ -> ())
  | Unbounded x 0 -> W.lemma_loop_lo_zero_is_star (v x)
  | Power x n -> R.lemma_loop_exact (v x) n
  | Reverse x ->
    lemma_models v x;
    (match view x with
     | Bounded y lo hi ->
       lemma_models v (H.reverse_expr y);
       W.lemma_reverse_loop (v y) lo hi
     | Unbounded y lo ->
       lemma_models v (H.reverse_expr y);
       W.lemma_reverse_loop_lo (v y) lo
     | _ ->
       (match S.view x with
        | S.Concat a b ->
          lemma_models v a;
          lemma_models v b;
          lemma_models v (H.reverse_expr a);
          lemma_models v (H.star (H.reverse_expr a));
          R.lemma_reverse_concat_lang (v a) (v b);
          W.lemma_reverse_star (v a);
          W.lemma_concat_congr (R.re_reverse (v b)) (R.re_reverse (v a))
            (R.re_star (R.re_reverse (v a))) (R.re_reverse (v a));
          W.lemma_concat_star_self_comm (R.re_reverse (v a))
        | _ -> ()))
  | _ -> ()

let lemma_check_language (#a:eqtype) (v:expr -> GTot (R.lang a)) (x y:expr) =
  if rewrite x = Some y then lemma_rewrite v x y else lemma_rewrite v y x

let lemma_check (#a:eqtype) (#base:sort -> Type0) (sigma:Z3.Datatype.Value.signature)
    (i:Z3.Datatype.Value.interpretation base sigma)
    (rho:Z3.Datatype.Value.environment base sigma [])
    (project:(s:sort -> Z3.Datatype.Value.value base sigma s -> GTot (R.lang a))) (x y:expr) =
  lemma_check_language (S.typed_language sigma i rho project) x y
