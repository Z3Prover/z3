module Z3.Regex.SingletonDispatch

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

open Z3.Ast.Syntax
module S = Z3.Regex.RewriteDispatch
module H = Z3.Regex.ReverseDispatch
module M = Z3.Regex.MembershipDispatch
module Q = Z3.Seq.RewriteDispatch
module G = Z3.Seq.GroundDispatch
module C = Z3.Seq.ConditionalDispatch
module W = Z3.Seq.Semantics
module QW = Z3.Seq.Rewrites
module R = Z3.Regex.Semantics
module RW = Z3.Regex.Rewrites
module P = Z3.Regex.SingletonLaws
module D = Z3.Ast.Scope
module V = Z3.Datatype.Value
module Classical = FStar.Classical

let lemma_to_re (#a:eqtype) (word:expr -> GTot (list a))
    (language:expr -> GTot (R.lang a)) (element:expr -> GTot a)
    (integer:expr -> GTot int) (boolean:expr -> GTot bool) (x:expr)
  : Lemma (requires model word language element integer boolean /\ Q.sequence_sort (get_sort x))
    (ensures language (M.to_re x) == R.re_to_re (word x)) =
  assert (M.singleton (M.to_re x) == Some x)

let lemma_reverse_singleton (#a:eqtype) (word:expr -> GTot (list a))
    (language:expr -> GTot (R.lang a)) (element:expr -> GTot a)
    (integer:expr -> GTot int) (boolean:expr -> GTot bool) (x:expr)
  : Lemma (requires model word language element integer boolean /\ Q.sequence_sort (get_sort x))
    (ensures R.equiv (language (H.reverse_expr (M.to_re x)))
      (R.re_to_re (W.reverse (word x)))) =
  lemma_to_re word language element integer boolean x;
  assert (H.view (H.reverse_expr (M.to_re x)) == H.Reverse (M.to_re x));
  assert (language (H.reverse_expr (M.to_re x)) == R.re_reverse (language (M.to_re x)));
  P.lemma_reverse_to_re (word x)

let rec lemma_singleton_word (#a:eqtype) (word:expr -> GTot (list a))
    (language:expr -> GTot (R.lang a)) (element:expr -> GTot a)
    (integer:expr -> GTot int) (boolean:expr -> GTot bool) (fuel:nat) (e out:expr)
  : Lemma (requires model word language element integer boolean /\
      singleton_word fuel e == Some out)
    (ensures Q.sequence_sort (get_sort out) /\
      get_sort e == SortApp ReSymbol [get_sort out] /\
      R.equiv (language e) (R.re_to_re (word out)))
    (decreases fuel) =
  match M.singleton e with
  | Some x -> ()
  | None ->
    (match H.view e with
     | H.Conditional condition x y ->
       (match singleton_word (fuel - 1) x, singleton_word (fuel - 1) y with
        | Some a, Some b ->
          lemma_singleton_word word language element integer boolean (fuel - 1) x a;
          lemma_singleton_word word language element integer boolean (fuel - 1) y b;
          C.lemma_conditional word element integer boolean out condition a b
        | _, _ -> ())
     | _ -> ())

let rec lemma_denote_concat (#a:eqtype) (element:expr -> GTot a) (xs ys:list expr)
  : Lemma (G.denote element (W.concat xs ys) ==
      W.concat (G.denote element xs) (G.denote element ys)) =
  match xs with [] -> () | _ :: rest -> lemma_denote_concat element rest ys

let rec lemma_denote_reverse (#a:eqtype) (element:expr -> GTot a) (xs:list expr)
  : Lemma (G.denote element (W.reverse xs) == W.reverse (G.denote element xs)) =
  match xs with
  | [] -> ()
  | x :: rest ->
    lemma_denote_reverse element rest;
    lemma_denote_concat element (W.reverse rest) [x]

let lemma_rewrite (#a:eqtype) (word:expr -> GTot (list a))
    (language:expr -> GTot (R.lang a)) (element:expr -> GTot a)
    (integer:expr -> GTot int) (boolean:expr -> GTot bool) (e out:expr) =
  match S.view e with
  | S.Concat x y ->
    (match singleton_word 16 x, singleton_word 16 y with
     | Some a, Some b ->
       lemma_singleton_word word language element integer boolean 16 x a;
       lemma_singleton_word word language element integer boolean 16 y b;
       Q.lemma_concat word element integer (get_sort a) [a; b];
       QW.lemma_concat_empty_r (word b);
       lemma_to_re word language element integer boolean (Q.concat_expr (get_sort a) [a; b]);
       assert (language e == R.re_concat (language x) (language y));
       assert (word (Q.concat_expr (get_sort a) [a; b]) == W.concat (word a) (word b));
       RW.lemma_concat_congr (language x) (language y)
         (R.re_to_re (word a)) (R.re_to_re (word b));
       RW.lemma_concat_to_re (word a) (word b)
     | _, _ -> ())
  | _ ->
    (match H.view e with
     | H.Reverse r ->
       (match M.singleton r with
        | Some x ->
          (match Q.view x with
           | Q.Concat [a; b] ->
             QW.lemma_concat_empty_r (word b);
             assert (word x == W.concat (word a) (word b));
             assert (language r == R.re_to_re (word x));
             assert (language e == R.re_reverse (language r));
             lemma_reverse_singleton word language element integer boolean a;
             lemma_reverse_singleton word language element integer boolean b;
             assert (S.view out == S.Concat (H.reverse_expr (M.to_re b))
               (H.reverse_expr (M.to_re a)));
             assert (language out == R.re_concat (language (H.reverse_expr (M.to_re b)))
               (language (H.reverse_expr (M.to_re a))));
             P.lemma_reverse_to_re (word x);
             R.lemma_reverse_concat (word a) (word b);
             RW.lemma_concat_congr
               (language (H.reverse_expr (M.to_re b)))
               (language (H.reverse_expr (M.to_re a)))
               (R.re_to_re (W.reverse (word b))) (R.re_to_re (W.reverse (word a)));
             RW.lemma_concat_to_re (W.reverse (word b)) (W.reverse (word a))
           | _ -> ())
        | _ -> ())
     | _ -> ())

let lemma_ground_reverse (#a:eqtype) (word:expr -> GTot (list a))
    (language:expr -> GTot (R.lang a)) (element:expr -> GTot a)
    (integer:expr -> GTot int) (boolean:expr -> GTot bool) (x y:expr) =
  match H.view x, M.singleton y with
  | H.Reverse r, Some b ->
    (match M.singleton r with
     | Some a ->
       (match G.evaluate 16 a, G.evaluate 16 b with
        | Some xs, Some ys ->
          G.lemma_evaluate word element integer boolean 16 a xs;
          G.lemma_evaluate word element integer boolean 16 b ys;
          lemma_denote_reverse element xs;
          P.lemma_reverse_to_re (word a)
        | _, _ -> ())
     | _ -> ())
  | _, _ -> ()

let lemma_check_language (#a:eqtype) (word:expr -> GTot (list a))
    (language:expr -> GTot (R.lang a)) (element:expr -> GTot a)
    (integer:expr -> GTot int) (boolean:expr -> GTot bool) (x y:expr) =
  if rewrite x = Some y then lemma_rewrite word language element integer boolean x y
  else if rewrite y = Some x then lemma_rewrite word language element integer boolean y x
  else if ground_reverse x y then lemma_ground_reverse word language element integer boolean x y
  else lemma_ground_reverse word language element integer boolean y x

#push-options "--fuel 1 --ifuel 0"
let lemma_check (#a:eqtype) (#base:sort -> Type0) (sigma:V.signature)
    (i:V.interpretation base sigma) (rho:V.environment base sigma [])
    (project:(s:sort -> V.value base sigma s -> GTot (R.lang a)))
    (word:expr -> GTot (list a)) (element:expr -> GTot a)
    (integer:expr -> GTot int) (boolean:expr -> GTot bool) (x y:expr) =
  lemma_check_language word (S.typed_language sigma i rho project) element integer boolean x y
#pop-options
