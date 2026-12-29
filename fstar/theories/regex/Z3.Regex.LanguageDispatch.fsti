module Z3.Regex.LanguageDispatch

#set-options "--fuel 3 --ifuel 1 --z3rlimit 10"

open Z3.Ast.Syntax
open Z3.Ast.Tags
module S = Z3.Regex.RewriteDispatch
module H = Z3.Regex.ReverseDispatch
module K = Z3.Regex.LoopDispatch
module M = Z3.Regex.MembershipDispatch
module N = Z3.Regex.GroundDispatch
module G = Z3.Seq.GroundDispatch
module C = Z3.Seq.ScalarDispatch
module Q = Z3.Seq.RewriteDispatch
module R = Z3.Regex.Semantics
module D = Z3.Ast.Scope
module V = Z3.Datatype.Value
module T = Z3.Seq.Semantics

let empty (r:expr) = C.equal r (S.empty_expr (get_sort r))
let empty_argument (e:expr) =
  match e with
  | App _ [x; y] ->
    if get_sort x <> H.string_regex_sort || get_sort y <> H.string_regex_sort ||
       e <> C.equal x y then None
    else if S.view y = S.Empty then Some x
    else if S.view x = S.Empty then Some y else None
  | _ -> None
let distribute (a b c:expr) =
  H.binary op_re_union "re.union"
    (H.binary op_re_inter "re.inter" a c)
    (H.binary op_re_inter "re.inter" b c)
let emptiness (r:expr) =
  match S.view r with
  | S.Union a b -> Some (M.connective true [empty a; empty b])
  | S.Concat a b -> Some (M.connective false [empty a; empty b])
  | S.Star _ -> Some (C.truth false)
  | S.Inter a b ->
    (match S.view a with S.Union u v -> Some (empty (distribute u v b)) | _ -> None)
  | _ ->
    (match K.view r with
     | K.Bounded a lo hi ->
       if lo > hi then None
       else if lo = 0 then Some (C.truth false) else Some (empty a)
     | _ ->
       (match N.range_view r with
        | Some (lo, hi) ->
          (match N.ground lo, N.ground hi with
           | Some [l], Some [h] -> if l <= h then Some (C.truth false) else None
           | _, _ -> None)
        | _ -> None))
let epsilon (r:expr) =
  S.view r = S.Epsilon ||
  (match M.singleton r with Some s -> N.ground s = Some [] | _ -> false)
let star_pair (x y:expr) =
  match S.view x,S.view y with
  | S.Star r,S.Union z t ->
    epsilon z &&
    (match S.view t with S.Concat a b -> a = r && b = x | _ -> false)
  | _,_ -> false
let star_equality (e:expr) =
  match e with
  | App _ [x;y] ->
    get_sort x = H.string_regex_sort && get_sort y = H.string_regex_sort &&
    e = C.equal x y && (star_pair x y || star_pair y x)
  | _ -> false
let rewrite (e:expr) =
  if star_equality e then Some (C.truth true)
  else match empty_argument e with Some r -> emptiness r | _ -> None
let reverse_concat (a b:expr) =
  H.binary op_re_concat "re.++" (H.reverse_expr (M.to_re b)) (H.reverse_expr (M.to_re a))
let singleton_reverse (x y:expr) =
  match H.view x with
  | H.Reverse r ->
    (match M.singleton r with
     | Some s ->
       if get_sort s <> G.string_sort then false else
       (match Q.view s with
        | Q.Unit _ -> y = M.to_re s
        | Q.Concat [a; b] -> y = reverse_concat a b
        | _ ->
          (match N.ground s, M.singleton y with
           | Some w, Some t -> N.ground t = Some (T.reverse w)
           | _, _ -> false))
     | _ -> false)
  | _ -> false
let directed (x y:expr) =
  if get_sort x = bool_sort then rewrite x = Some y else singleton_reverse x y
let check (x y:expr) =
  if not (Some? (expression_budget 512 x)) || not (Some? (expression_budget 512 y)) then false
  else if not (D.scoped [] x) || not (D.scoped [] y) || get_sort x <> get_sort y then false
  else directed x y || directed y x

(* Primitive equality is extensional equality of languages, not a rewrite axiom. *)
let model (word:expr -> GTot (list int)) (language:expr -> GTot (R.lang int))
    (element:expr -> GTot int) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (predicate:expr -> int -> bool) : GTot prop =
  N.model word language element integer boolean predicate /\
  (forall x y. get_sort x == H.string_regex_sort /\ get_sort y == H.string_regex_sort ==>
    (boolean (C.equal x y) == true <==> R.equiv (language x) (language y)))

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
