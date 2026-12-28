module Z3.Regex.RangeEmptinessDispatch

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

open Z3.Ast.Syntax
open Z3.Ast.Tags
module S = Z3.Regex.RewriteDispatch
module H = Z3.Regex.ReverseDispatch
module M = Z3.Regex.MembershipDispatch
module Q = Z3.Seq.RewriteDispatch
module C = Z3.Seq.ScalarDispatch
module G = Z3.Seq.GroundDispatch
module K = Z3.Seq.CharacterDispatch
module R = Z3.Regex.Semantics
module D = Z3.Ast.Scope
module V = Z3.Datatype.Value
module L = FStar.List.Tot

let regex_sort = SortApp ReSymbol [G.string_sort]
let range_view (e:expr) =
  match e with
  | App _ [x; y] ->
    if get_sort x = G.string_sort && get_sort y = G.string_sort &&
       e = H.range_expr x y then Some (x, y) else None
  | _ -> None
let equality_view (e:expr) =
  match e with
  | App _ [x; y] ->
    if get_sort x = regex_sort && get_sort y = regex_sort &&
       e = C.equal x y then Some (x, y) else None
  | _ -> None
let is_empty (x:expr) = C.equal x (S.empty_expr regex_sort)
let bad_length (x:expr) =
  match G.evaluate 16 x with Some xs -> L.length xs <> 1 | _ -> false
let range_empty (e:expr) : option bool =
  match range_view e with
  | Some (x, y) ->
    if bad_length x || bad_length y then Some true
    else (match K.word_value x, K.word_value y with
      | Some [lo], Some [hi] -> Some (hi < lo)
      | _, _ -> None)
  | _ -> None
let rewrite_range (e:expr) : option expr =
  match range_view e with
  | Some (x, y) ->
    if bad_length x || bad_length y then Some (S.empty_expr regex_sort)
    else (match K.word_value x, K.word_value y with
      | Some [lo], Some [hi] ->
        if hi < lo then Some (S.empty_expr regex_sort)
        else if lo = hi then Some (M.to_re x) else None
      | _, _ -> None)
  | _ -> None
let distribute (a b c:expr) =
  H.binary op_re_union "re.union"
    (H.binary op_re_inter "re.inter" a c)
    (H.binary op_re_inter "re.inter" b c)
let rewrite_empty (r:expr) : option expr =
  match S.view r with
  | S.Empty -> Some (C.truth true)
  | S.Full | S.Epsilon | S.Star _ -> Some (C.truth false)
  | S.Union a b -> Some (M.connective true [is_empty a; is_empty b])
  | S.Concat a b -> Some (M.connective false [is_empty a; is_empty b])
  | S.Inter a b ->
    (match S.view a, S.view b with
     | S.Union x y, _ -> Some (is_empty (distribute x y b))
     | _, S.Union x y -> Some (is_empty (distribute x y a))
     | _, _ -> None)
  | _ ->
    (match M.singleton r with
     | Some _ -> Some (C.truth false)
     | _ ->
       if H.view r = H.AllChar then Some (C.truth false)
       else (match range_empty r with Some b -> Some (C.truth b) | _ -> None))
let rewrite_boolean (e:expr) : option expr =
  match equality_view e with
  | Some (x, y) ->
    if S.view y = S.Empty then rewrite_empty x
    else if S.view x = S.Empty then rewrite_empty y else None
  | _ -> None
let check (x y:expr) =
  Some? (expression_budget 512 x) && Some? (expression_budget 512 y) &&
  D.scoped [] x && D.scoped [] y && get_sort x = get_sort y &&
  (if get_sort x = bool_sort then
     rewrite_boolean x = Some y || rewrite_boolean y = Some x
   else if get_sort x = regex_sort then
     rewrite_range x = Some y || rewrite_range y = Some x
   else false)

type character = n:int{G.valid_character n}
(* The model below restricts this total adapter to valid String words. *)
let as_character (n:int) : character = if G.valid_character n then n else 0
let characters (xs:list int) : list character = L.map as_character xs
let range_language (lo hi:list int) : GTot (R.lang character) =
  match lo, hi with
  | [a], [b] -> R.re_range #character (fun c -> a <= c && c <= b)
  | _, _ -> R.re_empty
let empty_language (#a:eqtype) (l:R.lang a) = R.equiv l R.re_empty
let boolean_meaning (boolean:expr -> GTot bool) (e:expr) : GTot prop =
  match M.view e with
  | M.Constant b -> b
  | M.Connective true [x; y] -> boolean x /\ boolean y
  | M.Connective false [x; y] -> boolean x \/ boolean y
  | _ -> boolean e

(* Primitive character ranges and extensional regex equality, not rewrite laws. *)
let model (word:expr -> GTot (list int)) (element integer:expr -> GTot int)
    (language:expr -> GTot (R.lang character))
    (boolean:expr -> GTot bool) : GTot prop =
  K.model word element integer boolean /\ S.model language /\
  (forall e. get_sort e == G.string_sort ==> L.for_all G.valid_character (word e)) /\
  (forall e x. M.singleton e == Some x /\ get_sort x == G.string_sort ==>
    language e == R.re_to_re (characters (word x))) /\
  (forall e. boolean e == true <==> boolean_meaning boolean e) /\
  (forall e. match range_view e with
    | Some (x, y) -> language e == range_language (word x) (word y)
    | None -> True) /\
  (forall e. H.view e == H.AllChar ==> language e == R.re_allchar) /\
  (forall e. match equality_view e with
    | Some (x, y) -> boolean e == true <==> R.equiv (language x) (language y)
    | None -> True)

val lemma_rewrite_range (word:expr -> GTot (list int)) (element integer:expr -> GTot int)
    (language:expr -> GTot (R.lang character))
    (boolean:expr -> GTot bool) (e out:expr)
  : Lemma (requires model word element integer language boolean /\ rewrite_range e == Some out)
          (ensures R.equiv (language e) (language out))
val lemma_rewrite_boolean (word:expr -> GTot (list int)) (element integer:expr -> GTot int)
    (language:expr -> GTot (R.lang character))
    (boolean:expr -> GTot bool) (e out:expr)
  : Lemma (requires model word element integer language boolean /\ rewrite_boolean e == Some out)
          (ensures boolean e == boolean out)
val lemma_check_values (word:expr -> GTot (list int)) (element integer:expr -> GTot int)
    (language:expr -> GTot (R.lang character))
    (boolean:expr -> GTot bool) (x y:expr)
  : Lemma (requires model word element integer language boolean /\ check x y)
          (ensures (get_sort x == bool_sort ==> boolean x == boolean y) /\
                   (get_sort x == regex_sort ==> R.equiv (language x) (language y)))
val lemma_check (#base:sort -> Type0) (sigma:V.signature)
    (i:V.interpretation base sigma) (rho:V.environment base sigma [])
    (regex_project:(s:sort -> V.value base sigma s -> GTot (R.lang character)))
    (boolean_project:(s:sort -> V.value base sigma s -> GTot bool))
    (word:expr -> GTot (list int)) (element integer:expr -> GTot int)
    (language:expr -> GTot (R.lang character))
    (boolean:expr -> GTot bool) (x y:expr)
  : Lemma (requires check x y /\ model word element integer language boolean /\
      (forall e. D.scoped [] e /\ get_sort e == bool_sort ==>
        boolean e == C.typed_boolean sigma i rho boolean_project e) /\
      (forall e. D.scoped [] e /\ get_sort e == regex_sort ==>
        R.equiv (language e) (S.typed_language sigma i rho regex_project e)) /\
      (forall (u v:V.value base sigma bool_sort).
        boolean_project bool_sort u == boolean_project bool_sort v ==> u == v) /\
      (forall (u v:V.value base sigma regex_sort).
        R.equiv (regex_project regex_sort u) (regex_project regex_sort v) ==> u == v))
    (ensures V.evaluate sigma i [] rho x == V.evaluate sigma i [] rho y)
