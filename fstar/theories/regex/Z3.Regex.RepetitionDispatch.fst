module Z3.Regex.RepetitionDispatch

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

open Z3.Ast.Syntax
module S = Z3.Regex.RewriteDispatch
module L = Z3.Regex.LoopDispatch
module P = Z3.Regex.RepetitionLaws
module R = Z3.Regex.Semantics
module C = Z3.Seq.ScalarDispatch
module M = Z3.Regex.MembershipDispatch
module D = Z3.Ast.Scope
module V = Z3.Datatype.Value
module W = Z3.Regex.Rewrites
module N = Z3.Regex.LoopLaws
module F = FStar.Classical

let lemma_models (#a:eqtype) (v:expr -> GTot (R.lang a)) (b:expr -> GTot bool) (e:expr)
  : Lemma (requires model v b)
    (ensures v e == S.meaning (S.view e) v /\ v e == L.meaning v e /\
      (b e == true <==> boolean_meaning v b e)) = ()

let lemma_piece (#a:eqtype) (v:expr -> GTot (R.lang a)) (b:expr -> GTot bool)
    (e:expr) (p:repetition)
  : Lemma (requires model v b /\ piece e == Some p)
    (ensures P.valid p.lower p.upper /\
      R.equiv (v e) (P.counted (v p.body) p.lower p.upper)) =
  lemma_models v b e;
  match L.view e with
  | L.Bounded x lo hi -> P.lemma_loop_counted (v x) lo hi
  | L.Unbounded x lo -> P.lemma_unbounded_counted (v x) lo
  | _ ->
    (match S.view e with
     | S.Star x -> P.lemma_star_counted (v x)
     | _ -> P.lemma_body_counted (v e))

let lemma_build (#a:eqtype) (v:expr -> GTot (R.lang a)) (b:expr -> GTot bool)
    (x:expr) (lo:nat) (hi:option nat)
  : Lemma (requires model v b /\ S.regex_sort (get_sort x))
    (ensures R.equiv (v (build x lo hi)) (P.counted (v x) lo hi)) =
  match hi with
  | Some n ->
    assert (L.view (L.bounded x lo n) == L.Bounded x lo n);
    lemma_models v b (L.bounded x lo n);
    P.lemma_loop_counted (v x) lo n
  | None ->
    assert (L.view (L.unbounded x lo) == L.Unbounded x lo);
    lemma_models v b (L.unbounded x lo);
    P.lemma_unbounded_counted (v x) lo

let lemma_piece_sort (e:expr) (p:repetition)
  : Lemma (requires S.regex_sort (get_sort e) /\ piece e == Some p)
    (ensures S.regex_sort (get_sort p.body)) =
  match L.view e with
  | L.Bounded _ _ _ | L.Unbounded _ _ -> ()
  | _ -> (match S.view e with S.Star _ -> () | _ -> ())

let lemma_plus_base (#a:eqtype) (v:expr -> GTot (R.lang a)) (b:expr -> GTot bool)
    (e x:expr)
  : Lemma (requires model v b /\ plus_base e == Some x)
    (ensures R.equiv (v e) (R.re_plus (v x))) =
  lemma_models v b e;
  match S.view e with
  | S.Concat y z ->
    lemma_models v b z;
    R.lemma_plus_is_concat_star (v x)
  | _ -> ()

let lemma_rewrite_regex (#a:eqtype) v b e out =
  lemma_models v b e;
  lemma_models v b out;
  match S.view e with
  | S.Concat x y ->
    (match piece x, piece y with
     | Some a, Some c ->
       lemma_piece v b x a;
       lemma_piece v b y c;
       lemma_piece_sort x a;
       lemma_build v b a.body (a.lower + c.lower) (P.upper_sum a.upper c.upper);
       W.lemma_concat_congr (v x) (v y)
         (P.counted (v a.body) a.lower a.upper)
         (P.counted (v c.body) c.lower c.upper);
       P.lemma_counted_concat (v a.body) a.lower a.upper c.lower c.upper
     | _, _ -> ())
  | _ ->
    (match L.view e with
     | L.Bounded x lo hi ->
       (match plus_base x with
        | Some y ->
          lemma_plus_base v b x y;
          let powers (n:nat) : Lemma (R.equiv (R.re_pow (v x) n)
              (R.re_pow (R.re_plus (v y)) n)) =
            N.lemma_power_congr (v x) (R.re_plus (v y)) n in
          F.forall_intro powers;
          P.lemma_bounded_plus (v y) lo hi;
          lemma_models v b x
        | _ -> ())
     | L.Unbounded x outer ->
       (match L.view x with
        | L.Unbounded y inner ->
          lemma_models v b x;
          P.lemma_nested_unbounded (v y) inner outer
        | _ -> ())
     | _ -> ())

let lemma_empty_shape (s:sort)
  : Lemma (requires S.regex_sort s)
    (ensures get_sort (S.empty_expr s) == s /\ S.view (S.empty_expr s) == S.Empty) = ()

let lemma_empty_test (#a:eqtype) (v:expr -> GTot (R.lang a)) (b:expr -> GTot bool) (x:expr)
  : Lemma (requires model v b /\ S.regex_sort (get_sort x))
    (ensures (b (is_empty x) == true <==> P.empty (v x))) =
  lemma_empty_shape (get_sort x);
  assert (equality_view (is_empty x) == Some (x, S.empty_expr (get_sort x)));
  lemma_models v b (S.empty_expr (get_sort x));
  lemma_models v b (is_empty x)

let lemma_false (#a:eqtype) (v:expr -> GTot (R.lang a)) (b:expr -> GTot bool)
  : Lemma (requires model v b) (ensures b (C.truth false) == false) =
  assert_norm (M.view (C.truth false) == M.Constant false);
  assert_norm (equality_view (C.truth false) == None);
  lemma_models v b (C.truth false)

let lemma_empty_rewrite (#a:eqtype) (v:expr -> GTot (R.lang a))
    (b:expr -> GTot bool) (e out:expr)
  : Lemma (requires model v b /\ rewrite_empty e == Some out)
    (ensures (P.empty (v e) <==> b out == true)) =
  lemma_models v b e;
  lemma_false v b;
  match L.view e with
  | L.Bounded x lo hi ->
    P.lemma_loop_counted (v x) lo hi;
    if lo = 0 then P.lemma_zero_nonempty (v x) (Some hi)
    else (
      P.lemma_positive_empty (v x) lo (Some hi);
      lemma_empty_test v b x)
  | L.Unbounded x lo ->
    P.lemma_unbounded_counted (v x) lo;
    if lo = 0 then P.lemma_zero_nonempty (v x) None
    else (
      P.lemma_positive_empty (v x) lo None;
      lemma_empty_test v b x)
  | _ -> ()

let lemma_rewrite_boolean (#a:eqtype) v b e out =
  lemma_models v b e;
  match equality_view e with
  | Some (x, y) ->
    lemma_models v b x;
    lemma_models v b y;
    if S.view y = S.Empty then lemma_empty_rewrite v b x out
    else lemma_empty_rewrite v b y out
  | _ -> ()

let lemma_check_values (#a:eqtype) v b x y =
  if get_sort x = bool_sort then
    (if rewrite_boolean x = Some y then lemma_rewrite_boolean v b x y
     else lemma_rewrite_boolean v b y x)
  else if rewrite_regex x = Some y then lemma_rewrite_regex v b x y
  else lemma_rewrite_regex v b y x

#push-options "--fuel 1 --ifuel 0"
let lemma_check (#a:eqtype) (#base:sort -> Type0) sigma i rho
    regex_project boolean_project language boolean x y =
  lemma_check_values language boolean x y;
  assert (D.scoped [] x /\ D.scoped [] y /\ get_sort x == get_sort y);
  if get_sort x = bool_sort then (
    assert (boolean x == C.typed_boolean sigma i rho boolean_project x);
    assert (boolean y == C.typed_boolean sigma i rho boolean_project y);
    assert (boolean_project bool_sort (V.evaluate sigma i [] rho x) ==
      boolean_project bool_sort (V.evaluate sigma i [] rho y)))
  else (
    let s = get_sort x in
    assert (S.regex_sort s);
    assert (R.equiv (language x) (S.typed_language sigma i rho regex_project x));
    assert (R.equiv (language y) (S.typed_language sigma i rho regex_project y));
    assert (R.equiv (regex_project s (V.evaluate sigma i [] rho x))
      (regex_project s (V.evaluate sigma i [] rho y))))
#pop-options
