module Z3.Regex.IntervalWordDispatch

#set-options "--fuel 3 --ifuel 1 --z3rlimit 10"

open Z3.Ast.Syntax
open Z3.Ast.Tags
module S = Z3.Regex.RewriteDispatch
module H = Z3.Regex.ReverseDispatch
module M = Z3.Regex.MembershipDispatch
module N = Z3.Regex.GroundDispatch
module G = Z3.Seq.GroundDispatch
module Q = Z3.Seq.RewriteDispatch
module C = Z3.Seq.ScalarDispatch
module J = Z3.Seq.ConditionalDispatch
module K = Z3.Seq.CharacterDispatch
module B = Z3.Seq.BoundaryDispatch
module R = Z3.Regex.Semantics
module T = Z3.Seq.Semantics
module D = Z3.Ast.Scope
module V = Z3.Datatype.Value

let interval (e:expr) : option (int & int) =
  match N.range_view e with
  | Some (lo, hi) ->
    (match N.ground lo, N.ground hi with
     | Some [l], Some [h] -> if l <= h then Some (l, h) else None
     | _, _ -> None)
  | _ -> None
let combine (kind l1 h1 l2 h2:int) : option (int & int) =
  if kind = op_re_union && l1 <= h2 + 1 && l2 <= h1 + 1 then
    Some ((if l1 <= l2 then l1 else l2), (if h1 <= h2 then h2 else h1))
  else if kind = op_re_inter then
    let lo = if l1 <= l2 then l2 else l1 in
    let hi = if h1 <= h2 then h1 else h2 in
    if lo <= hi then Some (lo, hi) else None
  else if kind = op_re_diff && l2 <= l1 && l1 <= h2 && h2 < h1 then Some (h2 + 1, h1)
  else None
let range_check (kind:int) (a b y:expr) =
  match interval a, interval b, interval y with
  | Some (l1,h1), Some (l2,h2), Some bounds -> combine kind l1 h1 l2 h2 = Some bounds
  | _, _, _ -> false
let regex_check (x y:expr) =
  match S.view x with
  | S.Union a b -> range_check op_re_union a b y
  | S.Inter a b -> range_check op_re_inter a b y
  | S.Diff a b -> range_check op_re_diff a b y
  | S.Concat a b ->
    (match M.singleton a, M.singleton b with
     | Some u, Some v ->
       get_sort u = G.string_sort && get_sort v = G.string_sort &&
       y = M.to_re (Q.concat_expr G.string_sort [u;v])
     | _, _ -> false)
  | _ -> false
let empty_concat (s a b:expr) : option expr =
  if N.ground s <> Some [] then None else
  match M.singleton b with
  | Some v -> Some (M.connective true [M.member s a; C.equal s v])
  | _ ->
    (match M.singleton a with
     | Some u -> Some (M.connective true [C.equal s u; M.member s b])
     | _ -> None)
let epsilon_union (s a b:expr) : option expr =
  match M.singleton a with
  | Some u ->
    if N.ground u = Some [] then
      Some (H.choose (C.equal (C.length s) (C.numeral 0)) (C.truth true) (M.member s b))
    else None
  | _ -> None
let conditional_singletons (s r:expr) : option expr =
  match H.view r with
  | H.Conditional c a b ->
    (match M.singleton a, M.singleton b with
     | Some u, Some v ->
       if get_sort u = G.string_sort && get_sort v = G.string_sort then
         Some (C.equal s (H.choose c u v)) else None
     | _, _ -> None)
  | _ -> None
let boolean_rewrite (e:expr) : option expr =
  match M.view e with
  | M.Member s r ->
    if get_sort s <> G.string_sort then None else
    (match S.view r with
     | S.Concat a b -> empty_concat s a b
     | S.Union a b -> epsilon_union s a b
     | _ -> conditional_singletons s r)
  | _ -> None
let directed (x y:expr) =
  if get_sort x = bool_sort then boolean_rewrite x = Some y
  else get_sort x = H.string_regex_sort && regex_check x y
let check (x y:expr) =
  if not (Some? (expression_budget 512 x)) || not (Some? (expression_budget 512 y)) then false
  else if not (D.scoped [] x) || not (D.scoped [] y) || get_sort x <> get_sort y then false
  else directed x y || directed y x

let length_one (x:expr) = C.equal (C.length x) (C.numeral 1)
let range_result (x lo hi:expr) =
  B.junction true [length_one lo;length_one hi;length_one x;
    K.less_equal lo x;K.less_equal x hi]
let range_membership (e:expr) =
  match M.view e with
  | M.Member x r ->
    (match N.range_view r with Some (lo,hi) -> Some (range_result x lo hi) | _ -> None)
  | _ -> None
let check_range (x y:expr) =
  get_sort x=bool_sort && get_sort y=bool_sort &&
  Some? (expression_budget 512 x) && Some? (expression_budget 512 y) &&
  D.scoped [] x && D.scoped [] y &&
  (range_membership x=Some y || range_membership y=Some x)
let range_model (word:expr -> GTot (list int)) (language:expr -> GTot (R.lang int))
    (element integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (predicate:expr -> int -> bool) : GTot prop =
  N.model word language element integer boolean predicate /\
  K.model word element integer boolean /\ B.model word element integer boolean
val lemma_check_range_values (word:expr -> GTot (list int))
    (language:expr -> GTot (R.lang int)) (element integer:expr -> GTot int)
    (boolean:expr -> GTot bool) (predicate:expr -> int -> bool) (x y:expr)
  : Lemma (requires range_model word language element integer boolean predicate /\ check_range x y)
    (ensures boolean x==boolean y)

(* Standard primitive meanings, not any of the accepted rewrite equations. *)
let model (word:expr -> GTot (list int)) (language:expr -> GTot (R.lang int))
    (element:expr -> GTot int) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (predicate:expr -> int -> bool) : GTot prop =
  N.model word language element integer boolean predicate /\
  J.model word element integer boolean /\
  (forall x y. get_sort x == Q.int_sort /\ get_sort y == Q.int_sort ==>
    (boolean (C.equal x y) == true <==> integer x == integer y)) /\
  (forall c x y. get_sort c == bool_sort /\ get_sort x == bool_sort /\ get_sort y == bool_sort ==>
    boolean (H.choose c x y) == (if boolean c then boolean x else boolean y))

val lemma_check_values (word:expr -> GTot (list int)) (language:expr -> GTot (R.lang int))
    (element:expr -> GTot int) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (predicate:expr -> int -> bool) (x y:expr)
  : Lemma (requires model word language element integer boolean predicate /\ check x y)
          (ensures (get_sort x == bool_sort ==> boolean x == boolean y) /\
            (get_sort x == H.string_regex_sort ==> R.equiv (language x) (language y)))
val lemma_check (#base:sort -> Type0) (sigma:V.signature)
    (i:V.interpretation base sigma) (rho:V.environment base sigma [])
    (project:(s:sort -> V.value base sigma s -> GTot (R.lang int)))
    (boolean_project:(s:sort -> V.value base sigma s -> GTot bool))
    (word:expr -> GTot (list int)) (element:expr -> GTot int)
    (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (predicate:expr -> int -> bool) (x y:expr)
  : Lemma (requires check x y /\
      model word (S.typed_language sigma i rho project) element integer boolean predicate /\
      (forall e. D.scoped [] e /\ get_sort e == bool_sort ==>
        boolean e == C.typed_boolean sigma i rho boolean_project e) /\
      (forall (s:sort) (u v:V.value base sigma s).
        s == H.string_regex_sort /\ R.equiv (project s u) (project s v) ==> u == v) /\
      (forall (u v:V.value base sigma bool_sort).
        boolean_project bool_sort u == boolean_project bool_sort v ==> u == v))
    (ensures V.evaluate sigma i [] rho x == V.evaluate sigma i [] rho y)
