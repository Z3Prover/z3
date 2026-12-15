module Z3.Seq.GroundPredicateDispatch

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

open Z3.Ast.Syntax
open Z3.Ast.Tags
module S = Z3.Seq.RewriteDispatch
module C = Z3.Seq.ScalarDispatch
module G = Z3.Seq.GroundDispatch
module H = Z3.Seq.SearchDispatch
module Q = Z3.Seq.Semantics
module D = Z3.Ast.Scope
module V = Z3.Datatype.Value
module L = FStar.List.Tot

type operation =
  | Equality
  | Contains
  | Prefix
let ground (op:operation) (x y:expr) : option bool =
  match G.evaluate 16 x, G.evaluate 16 y with
  | Some xs, Some ys ->
    if op = Equality && Q.len xs <> Q.len ys then Some false
    else if H.word xs && H.word ys then
      Some (match op with
            | Equality -> xs = ys
            | Contains -> Q.contains xs ys
            | Prefix -> Q.is_prefix xs ys)
    else None
  | _ -> None
let chunk (needle:list expr) (x:expr) =
  match G.evaluate 16 x with
  | Some xs -> H.word xs && Q.contains xs needle
  | _ -> false
let contains (x y:expr) : option bool =
  match ground Contains x y with
  | Some b -> Some b
  | None ->
    (match S.view x, G.evaluate 16 y with
     | S.Concat xs, Some ys ->
       if H.word ys && L.existsb (chunk ys) (S.flatten 512 xs) then Some true else None
     | _ -> None)
let prefix (x y:expr) : option bool =
  match ground Prefix x y with
  | Some b -> Some b
  | None ->
    (match G.evaluate 16 x, S.view y with
     | Some xs, S.Concat (head :: _) ->
       (match G.evaluate 16 head with
        | Some ys ->
          if H.word xs && H.word ys && Q.is_prefix xs ys then Some true else None
        | _ -> None)
     | _ -> None)
let value (e:expr) : option bool =
  match C.boolean_view e with
  | C.Constant b -> Some b
  | C.Equal x y -> ground Equality x y
  | C.Contains x y -> contains x y
  | C.Prefix x y -> prefix x y
  | _ -> None
let check (x y:expr) =
  Some? (expression_budget 512 x) && Some? (expression_budget 512 y) &&
  D.scoped [] x && D.scoped [] y &&
  get_sort x = bool_sort && get_sort y = bool_sort &&
  Some? (value x) && value x = value y
let model (#a:eqtype) (v:expr -> GTot (Q.seq a)) (element:expr -> GTot a)
    (integer:expr -> GTot int) (boolean:expr -> GTot bool) : GTot prop =
  G.model v element integer boolean /\ H.alphabet element
let meaning (#a:eqtype) (op:operation) (xs ys:Q.seq a) : GTot bool =
  match op with
  | Equality -> xs = ys
  | Contains -> Q.semantic_contains xs ys
  | Prefix -> Q.semantic_prefix xs ys

val lemma_ground (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (op:operation) (x y:expr) (b:bool)
  : Lemma (requires model v element integer boolean /\ ground op x y == Some b)
          (ensures meaning op (v x) (v y) == b)
val lemma_value (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (e:expr) (b:bool)
  : Lemma (requires model v element integer boolean /\ value e == Some b)
          (ensures boolean e == b)
val lemma_check (#a:eqtype) (#base:sort -> Type0) (sigma:V.signature)
    (i:V.interpretation base sigma) (rho:V.environment base sigma [])
    (sequence:expr -> GTot (Q.seq a)) (element:expr -> GTot a)
    (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (project:(s:sort -> V.value base sigma s -> GTot bool)) (x y:expr)
  : Lemma (requires check x y /\ model sequence element integer boolean /\
      (forall e. D.scoped [] e /\ get_sort e == bool_sort ==>
        boolean e == C.typed_boolean sigma i rho project e) /\
      (forall (s:sort) (u v:V.value base sigma s).
        s == bool_sort /\ project s u == project s v ==> u == v))
    (ensures V.evaluate sigma i [] rho x == V.evaluate sigma i [] rho y)
