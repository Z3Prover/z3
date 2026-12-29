module Z3.Regex.MembershipDispatch

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

open Z3.Ast.Syntax
module S = Z3.Regex.RewriteDispatch
module Q = Z3.Seq.RewriteDispatch
module C = Z3.Seq.ScalarDispatch
module R = Z3.Regex.Semantics
module W = Z3.Regex.Rewrites

let lemma_models (#a:eqtype) (word:expr -> GTot (list a))
    (language:expr -> GTot (R.lang a)) (boolean:expr -> GTot bool) (e:expr)
  : Lemma (requires model word language boolean)
    (ensures (boolean e == true <==> meaning word language boolean e) /\
      language e == S.meaning (S.view e) language) = ()

let lemma_star_empty (#a:eqtype) (l:R.lang a)
  : Lemma (R.mem [] (R.re_star l)) =
  FStar.Classical.exists_intro (fun n -> R.mem [] (R.re_pow l n)) 0

let lemma_signed (#a:eqtype) (word:expr -> GTot (list a))
    (language:expr -> GTot (R.lang a)) (boolean:expr -> GTot bool)
    (e x r:expr) (negative:bool)
  : Lemma (requires model word language boolean /\ signed_member e == Some (x, r, negative))
    (ensures (boolean e == true <==>
      (if negative then ~(R.mem (word x) (language r)) else R.mem (word x) (language r))) /\
      get_sort r == SortApp ReSymbol [get_sort x]) =
  lemma_models word language boolean e;
  match view e with Negate p -> lemma_models word language boolean p | _ -> ()

let lemma_combined (#a:eqtype) (language:expr -> GTot (R.lang a))
    (both:bool) (r s:expr) (nr ns:bool) (w:list a)
  : Lemma (requires S.model language /\ S.regex_sort (get_sort r) /\ get_sort r == get_sort s)
    (ensures R.mem w (language (combined both r s nr ns)) <==>
      (let p = if nr then ~(R.mem w (language r)) else R.mem w (language r) in
       let q = if ns then ~(R.mem w (language s)) else R.mem w (language s) in
       if both then p /\ q else p \/ q)) =
  let ty = get_sort r in
  let cr = S.complement_expr ty r in
  let cs = S.complement_expr ty s in
  assert (language cr == S.meaning (S.view cr) language);
  assert (language cs == S.meaning (S.view cs) language);
  if nr && ns then (
    let mid = S.binary_expr ty (if both then Z3.Ast.Tags.op_re_union else Z3.Ast.Tags.op_re_inter)
      (if both then "re.union" else "re.inter") r s in
    assert (language mid == S.meaning (S.view mid) language))

let lemma_rewrite (#a:eqtype) word language boolean e out =
  lemma_models word language boolean e;
  lemma_models word language boolean out;
  match view e with
  | Member x r ->
    lemma_models word language boolean r;
    (match S.view r with
     | S.Star body -> lemma_star_empty (language body)
     | _ -> ())
  | Negate p ->
    lemma_models word language boolean p;
    (match view p with Member _ r -> lemma_models word language boolean r | _ -> ())
  | Connective both [p; q] ->
    (match signed_member p, signed_member q with
     | Some (x, r, nr), Some (_, s, ns) ->
       lemma_signed word language boolean p x r nr;
       lemma_signed word language boolean q x s ns;
       lemma_combined language both r s nr ns (word x)
     | _, _ -> ())
  | _ -> ()

let lemma_strip (#a:eqtype) (word:expr -> GTot (list a))
    (language:expr -> GTot (R.lang a)) (boolean:expr -> GTot bool) (e:expr)
  : Lemma (requires model word language boolean)
          (ensures boolean (strip e) == boolean e) =
  lemma_models word language boolean e

let lemma_check_values (#a:eqtype) word language boolean x y =
  lemma_strip word language boolean x;
  lemma_strip word language boolean y;
  if rewrite x = Some (strip y) then lemma_rewrite word language boolean x (strip y)
  else lemma_rewrite word language boolean y (strip x)

let lemma_check (#a:eqtype) (#base:sort -> Type0) sigma i rho boolean_project word language boolean x y =
  lemma_check_values word language boolean x y
