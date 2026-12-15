module Z3.Regex.MembershipDispatch

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

open Z3.Ast.Syntax
open Z3.Ast.Tags
module S = Z3.Regex.RewriteDispatch
module Q = Z3.Seq.RewriteDispatch
module C = Z3.Seq.ScalarDispatch
module R = Z3.Regex.Semantics
module D = Z3.Ast.Scope
module V = Z3.Datatype.Value
module L = FStar.List.Tot

let member (x r:expr) =
  let s = get_sort x in
  App (S.decl 442 (Q.seq_name s "str.in_re" "seq.in.re")
    [s; get_sort r] bool_sort) [x; r]
let negate (x:expr) = App (S.decl op_not "not" [bool_sort] bool_sort) [x]
let connective (both:bool) (xs:list expr) =
  App (S.decl (if both then op_and else op_or) (if both then "and" else "or")
    (L.map (fun _ -> bool_sort) xs) bool_sort) xs
let to_re (x:expr) =
  let s = get_sort x in
  App (S.decl op_seq_to_re (S.to_re_name s) [s] (SortApp ReSymbol [s])) [x]
let singleton (r:expr) : option expr =
  match r with
  | App _ [x] -> if Q.sequence_sort (get_sort x) && r = to_re x then Some x else None
  | _ -> None
type shape =
  | Member : expr -> expr -> shape
  | Negate : expr -> shape
  | Connective : bool -> list expr -> shape
  | Equal : expr -> expr -> shape
  | Constant : bool -> shape
  | Other
let view (e:expr) =
  if e = C.truth true then Constant true else if e = C.truth false then Constant false
  else match e with
  | App _ [x; r] ->
    if Q.sequence_sort (get_sort x) && get_sort r = SortApp ReSymbol [get_sort x] &&
       e = member x r then Member x r
    else if Q.sequence_sort (get_sort x) && get_sort x = get_sort r && e = C.equal x r
    then Equal x r
    else if Q.same_sorts bool_sort [x; r] && e = connective true [x; r]
    then Connective true [x; r]
    else if Q.same_sorts bool_sort [x; r] && e = connective false [x; r]
    then Connective false [x; r] else Other
  | App _ [x] ->
    if get_sort x <> bool_sort then Other
    else if e = negate x then Negate x
    else if e = connective true [x] then Connective true [x]
    else if e = connective false [x] then Connective false [x] else Other
  | _ -> Other
let strip (e:expr) =
  match view e with Connective _ [x] -> x | _ -> e
let signed_member (e:expr) : option (expr & expr & bool) =
  match view e with
  | Member x r -> Some (x, r, false)
  | Negate a -> (match view a with Member x r -> Some (x, r, true) | _ -> None)
  | _ -> None
let combined (both:bool) (a b:expr) (na nb:bool) =
  let s = get_sort a in
  if na && nb then
    S.complement_expr s (S.binary_expr s (if both then op_re_union else op_re_inter)
      (if both then "re.union" else "re.inter") a b)
  else
    S.binary_expr s (if both then op_re_inter else op_re_union)
      (if both then "re.inter" else "re.union")
      (if na then S.complement_expr s a else a)
      (if nb then S.complement_expr s b else b)
let rewrite (e:expr) : option expr =
  match view e with
  | Member x r ->
    (match S.view r with
     | S.Empty -> Some (C.truth false)
     | S.Full -> Some (C.truth true)
     | S.Star _ | S.Option _ ->
       if Q.view x = Q.Empty then Some (C.truth true) else None
     | _ -> (match singleton r with Some y -> Some (C.equal x y) | _ -> None))
  | Negate a ->
    (match view a with
     | Member x r -> (match S.view r with S.Complement b -> Some (member x b) | _ -> None)
     | _ -> None)
  | Connective both [a; b] ->
    (match signed_member a, signed_member b with
     | Some (x, r, na), Some (y, s, nb) ->
       if x = y then Some (member x (combined both r s na nb)) else None
     | _, _ -> None)
  | _ -> None
let check (x y:expr) =
  Some? (expression_budget 512 x) && Some? (expression_budget 512 y) &&
  D.scoped [] x && D.scoped [] y && get_sort x = bool_sort && get_sort y = bool_sort &&
  (rewrite x = Some (strip y) || rewrite y = Some (strip x))

let meaning (#a:eqtype) (word:expr -> GTot (list a)) (language:expr -> GTot (R.lang a))
    (boolean:expr -> GTot bool) (e:expr) : GTot prop =
  match view e with
  | Member x r -> R.mem (word x) (language r)
  | Negate x -> boolean x == false
  | Connective true [x; y] -> boolean x /\ boolean y
  | Connective false [x; y] -> boolean x \/ boolean y
  | Connective _ [x] -> boolean x
  | Equal x y -> word x == word y
  | Constant b -> b
  | _ -> boolean e
let model (#a:eqtype) (word:expr -> GTot (list a)) (language:expr -> GTot (R.lang a))
    (boolean:expr -> GTot bool) : GTot prop =
  S.model language /\
  (forall e. Q.view e == Q.Empty ==> word e == []) /\
  (forall e x. singleton e == Some x ==> language e == R.re_to_re (word x)) /\
  (forall e. boolean e == true <==> meaning word language boolean e)

val lemma_rewrite (#a:eqtype) (word:expr -> GTot (list a))
    (language:expr -> GTot (R.lang a)) (boolean:expr -> GTot bool) (e out:expr)
  : Lemma (requires model word language boolean /\ rewrite e == Some out)
          (ensures boolean e == boolean out)
val lemma_check_values (#a:eqtype) (word:expr -> GTot (list a))
    (language:expr -> GTot (R.lang a)) (boolean:expr -> GTot bool) (x y:expr)
  : Lemma (requires model word language boolean /\ check x y)
          (ensures boolean x == boolean y)
val lemma_check (#a:eqtype) (#base:sort -> Type0) (sigma:V.signature)
    (i:V.interpretation base sigma) (rho:V.environment base sigma [])
    (boolean_project:(s:sort -> V.value base sigma s -> GTot bool))
    (word:expr -> GTot (list a)) (language:expr -> GTot (R.lang a))
    (boolean:expr -> GTot bool) (x y:expr)
  : Lemma (requires check x y /\
      model word language boolean /\
      (forall e. D.scoped [] e /\ get_sort e == bool_sort ==>
        boolean e == C.typed_boolean sigma i rho boolean_project e) /\
      (forall (u v:V.value base sigma bool_sort).
        boolean_project bool_sort u == boolean_project bool_sort v ==> u == v))
    (ensures V.evaluate sigma i [] rho x == V.evaluate sigma i [] rho y)
