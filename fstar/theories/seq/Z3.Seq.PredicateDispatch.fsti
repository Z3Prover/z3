module Z3.Seq.PredicateDispatch

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

open Z3.Ast.Syntax
open Z3.Ast.Tags
module S = Z3.Seq.RewriteDispatch
module C = Z3.Seq.ScalarDispatch
module Q = Z3.Seq.Semantics
module D = Z3.Ast.Scope
module V = Z3.Datatype.Value

let binary (tag:int) (x y:expr) =
  App (S.decl tag (if tag = op_and then "and" else "or")
       [bool_sort; bool_sort] bool_sort) [x; y]
let both (x y:expr) = binary op_and x y
let either (x y:expr) = binary op_or x y
let contains (x y:expr) = C.predicate C.op_contains x y
let prefix (x y:expr) = C.predicate C.op_prefix x y
let suffix (x y:expr) = C.predicate C.op_suffix x y

type logic_shape =
  | ElementEqual : expr -> expr -> logic_shape
  | Both : expr -> expr -> logic_shape
  | Either : expr -> expr -> logic_shape
  | Other

let logic_view (e:expr) =
  match e with
  | App _ [x; y] ->
    if get_sort x = bool_sort && get_sort y = bool_sort && e = both x y then Both x y
    else if get_sort x = bool_sort && get_sort y = bool_sort && e = either x y then Either x y
    else if get_sort x = get_sort y && not (S.sequence_sort (get_sort x)) &&
            e = C.equal x y then ElementEqual x y else Other
  | _ -> Other

let concat_pair (e:expr) =
  match S.view e with S.Concat [x; y] -> Some (x, y) | _ -> None
let is_unit (e:expr) = match S.view e with S.Unit _ -> true | _ -> false

let rewrite_predicate (e:expr) : option expr =
  match C.boolean_view e with
  | C.Equal x y ->
    (match S.view x, S.view y with
     | S.Unit a, S.Unit b ->
       if not (S.sequence_sort (get_sort a)) then Some (C.equal a b) else None
     | S.Unit _, S.Concat [a; b] | S.Concat [a; b], S.Empty ->
       if is_unit a && is_unit b then Some (C.truth false) else None
     | _ -> None)
  | C.Contains x y ->
    (match S.view x, S.view y with
     | S.Unit _, S.Unit _ -> Some (C.equal x y)
     | S.Unit _, _ ->
       Some (either (C.equal y (S.empty_expr (get_sort y))) (C.equal x y))
     | S.Concat [a; b], S.Unit _ ->
       if is_unit a && is_unit b then Some (either (C.equal a y) (C.equal b y))
       else Some (either (contains a y) (contains b y))
     | S.Concat [a; b], S.Concat [c; d] ->
       (match concat_pair b with
        | Some (f, _) -> if a = c && f = d then Some (C.truth true) else None
        | _ -> None)
     | _ -> None)
  | C.Prefix x y ->
    (match concat_pair x with
     | Some (a, b) ->
       if a = y then Some (C.equal b (S.empty_expr (get_sort b)))
       else (match concat_pair y with
         | Some (c, d) ->
           if a = c then Some (prefix b d)
           else if is_unit a && is_unit c then
             if b = d then Some (C.equal a c)
             else (match concat_pair d with
               | Some (f, _) ->
                 if b = f then Some (C.equal a c)
                 else Some (both (C.equal a c) (prefix b d))
               | _ -> Some (both (C.equal a c) (prefix b d)))
           else None
         | _ -> None)
     | _ -> None)
  | C.Suffix x y ->
    (match concat_pair x, concat_pair y with
     | Some (a, b), Some (c, d) -> if b = d then Some (suffix a c) else None
     | _ -> None)
  | _ -> None

let rewrite (e:expr) =
  match C.rewrite_boolean e with
  | Some out -> Some out
  | None ->
    (match logic_view e with
     | ElementEqual x y -> if x = y then Some (C.truth true) else None
     | _ -> rewrite_predicate e)
let rec normalize (fuel:nat) (e:expr) : expr =
  if fuel = 0 then e else
  match rewrite e with None -> e | Some out -> normalize (fuel - 1) out
let check (x y:expr) =
  Some? (expression_budget 512 x) && Some? (expression_budget 512 y) &&
  D.scoped [] x && D.scoped [] y && get_sort x = bool_sort && get_sort y = bool_sort &&
  normalize 8 x = normalize 8 y &&
  (normalize 8 x <> x || normalize 8 y <> y)

let logic_meaning (#a:eqtype) (element:expr -> GTot a)
    (boolean:expr -> GTot bool) (e:expr) : GTot bool =
  match logic_view e with
  | ElementEqual x y -> element x = element y
  | Both x y -> boolean x && boolean y
  | Either x y -> boolean x || boolean y
  | Other -> boolean e
let model (#a:eqtype) (v:expr -> GTot (Q.seq a)) (element:expr -> GTot a)
    (integer:expr -> GTot int) (boolean:expr -> GTot bool) : GTot prop =
  C.model v element integer boolean /\
  (forall e. boolean e == logic_meaning element boolean e)

val lemma_rewrite (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (e out:expr)
  : Lemma (requires model v element integer boolean /\ rewrite e == Some out)
          (ensures boolean e == boolean out)
val lemma_check_predicate (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (x y:expr)
  : Lemma (requires model v element integer boolean /\ check x y)
          (ensures boolean x == boolean y)
val lemma_check (#a:eqtype) (#base:sort -> Type0) (sigma:V.signature)
    (i:V.interpretation base sigma) (rho:V.environment base sigma [])
    (v:expr -> GTot (Q.seq a)) (element:expr -> GTot a)
    (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (project:(s:sort -> V.value base sigma s -> GTot bool)) (x y:expr)
  : Lemma (requires model v element integer boolean /\ check x y /\
      (forall e. D.scoped [] e /\ get_sort e == bool_sort ==>
        boolean e == C.typed_boolean sigma i rho project e) /\
      (forall (s:sort) (u w:V.value base sigma s).
        s == bool_sort /\ project s u == project s w ==> u == w))
    (ensures V.evaluate sigma i [] rho x == V.evaluate sigma i [] rho y)
