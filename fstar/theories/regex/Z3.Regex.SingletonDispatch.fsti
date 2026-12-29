module Z3.Regex.SingletonDispatch

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

open Z3.Ast.Syntax
open Z3.Ast.Tags
module S = Z3.Regex.RewriteDispatch
module H = Z3.Regex.ReverseDispatch
module M = Z3.Regex.MembershipDispatch
module Q = Z3.Seq.RewriteDispatch
module G = Z3.Seq.GroundDispatch
module C = Z3.Seq.ConditionalDispatch
module W = Z3.Seq.Semantics
module R = Z3.Regex.Semantics
module D = Z3.Ast.Scope
module V = Z3.Datatype.Value

let rec singleton_word (fuel:nat) (e:expr) : Tot (option expr) (decreases fuel) =
  if fuel = 0 then None else
  match M.singleton e with
  | Some x -> Some x
  | None ->
    (match H.view e with
     | H.Conditional condition x y ->
       (match singleton_word (fuel - 1) x, singleton_word (fuel - 1) y with
        | Some a, Some b -> Some (C.choose condition a b)
        | _, _ -> None)
     | _ -> None)
let rewrite (e:expr) : option expr =
  match S.view e with
  | S.Concat x y ->
    (match singleton_word 16 x, singleton_word 16 y with
     | Some a, Some b -> Some (M.to_re (Q.concat_expr (get_sort a) [a; b]))
     | _, _ -> None)
  | _ ->
    (match H.view e with
     | H.Reverse r ->
       (match M.singleton r with
        | Some x ->
          (match Q.view x with
           | Q.Concat [a; b] ->
             Some (H.binary op_re_concat "re.++"
               (H.reverse_expr (M.to_re b)) (H.reverse_expr (M.to_re a)))
           | _ -> None)
        | _ -> None)
     | _ -> None)
let ground_reverse (x y:expr) =
  match H.view x, M.singleton y with
  | H.Reverse r, Some b ->
    (match M.singleton r with
     | Some a ->
       (match G.evaluate 16 a, G.evaluate 16 b with
        | Some xs, Some ys -> ys = W.reverse xs
        | _, _ -> false)
     | _ -> false)
  | _, _ -> false
let check (x y:expr) =
  Some? (expression_budget 512 x) && Some? (expression_budget 512 y) &&
  D.scoped [] x && D.scoped [] y && get_sort x = get_sort y &&
  S.regex_sort (get_sort x) &&
  (rewrite x = Some y || rewrite y = Some x || ground_reverse x y || ground_reverse y x)
let meaning (#a:eqtype) (language:expr -> GTot (R.lang a))
    (boolean:expr -> GTot bool) (e:expr) : GTot (R.lang a) =
  match H.view e with
  | H.Reverse r -> R.re_reverse (language r)
  | H.Conditional condition x y -> if boolean condition then language x else language y
  | _ -> language e
let model (#a:eqtype) (word:expr -> GTot (list a)) (language:expr -> GTot (R.lang a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
  : GTot prop =
  C.model word element integer boolean /\ S.model language /\
  (forall e x. M.singleton e == Some x ==> language e == R.re_to_re (word x)) /\
  (forall e. language e == meaning language boolean e)

val lemma_singleton_word (#a:eqtype) (word:expr -> GTot (list a))
    (language:expr -> GTot (R.lang a)) (element:expr -> GTot a)
    (integer:expr -> GTot int) (boolean:expr -> GTot bool) (fuel:nat) (e out:expr)
  : Lemma (requires model word language element integer boolean /\
      singleton_word fuel e == Some out)
    (ensures Q.sequence_sort (get_sort out) /\
      get_sort e == SortApp ReSymbol [get_sort out] /\
      R.equiv (language e) (R.re_to_re (word out)))
val lemma_rewrite (#a:eqtype) (word:expr -> GTot (list a))
    (language:expr -> GTot (R.lang a)) (element:expr -> GTot a)
    (integer:expr -> GTot int) (boolean:expr -> GTot bool) (e out:expr)
  : Lemma (requires model word language element integer boolean /\ rewrite e == Some out)
    (ensures R.equiv (language e) (language out))
val lemma_ground_reverse (#a:eqtype) (word:expr -> GTot (list a))
    (language:expr -> GTot (R.lang a)) (element:expr -> GTot a)
    (integer:expr -> GTot int) (boolean:expr -> GTot bool) (x y:expr)
  : Lemma (requires model word language element integer boolean /\ ground_reverse x y)
    (ensures R.equiv (language x) (language y))
val lemma_check_language (#a:eqtype) (word:expr -> GTot (list a))
    (language:expr -> GTot (R.lang a)) (element:expr -> GTot a)
    (integer:expr -> GTot int) (boolean:expr -> GTot bool) (x y:expr)
  : Lemma (requires model word language element integer boolean /\ check x y)
    (ensures R.equiv (language x) (language y))
val lemma_check (#a:eqtype) (#base:sort -> Type0) (sigma:V.signature)
    (i:V.interpretation base sigma) (rho:V.environment base sigma [])
    (project:(s:sort -> V.value base sigma s -> GTot (R.lang a)))
    (word:expr -> GTot (list a)) (element:expr -> GTot a)
    (integer:expr -> GTot int) (boolean:expr -> GTot bool) (x y:expr)
  : Lemma (requires check x y /\
      model word (S.typed_language sigma i rho project) element integer boolean /\
      (forall (s:sort) (u v:V.value base sigma s).
        S.regex_sort s /\ R.equiv (project s u) (project s v) ==> u == v))
    (ensures V.evaluate sigma i [] rho x == V.evaluate sigma i [] rho y)
