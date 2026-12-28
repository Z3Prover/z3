module Z3.Regex.MembershipStructureDispatch

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

open Z3.Ast.Syntax
open Z3.Ast.Tags
module S = Z3.Regex.RewriteDispatch
module M = Z3.Regex.MembershipDispatch
module Q = Z3.Seq.RewriteDispatch
module C = Z3.Seq.ScalarDispatch
module R = Z3.Regex.Semantics
module W = Z3.Seq.Semantics
module D = Z3.Ast.Scope
module V = Z3.Datatype.Value

let choice (p x y:expr) =
  let s = get_sort x in
  App (S.decl op_ite "if" [bool_sort; s; s] s) [p; x; y]
let choice_view (e:expr) =
  match e with
  | App _ [p; x; y] ->
    if get_sort p = bool_sort && valid_sort (get_sort x) &&
       get_sort x = get_sort y && e = choice p x y then Some (p, x, y) else None
  | _ -> None
let empty_test (x:expr) = C.equal (C.length x) (C.numeral 0)
let simple_member (x r:expr) =
  match M.singleton r with Some y -> C.equal x y | None -> M.member x r
let combine (both:bool) (x y:option bool) : option bool =
  match x, y with
  | Some a, Some b -> Some (if both then a && b else a || b)
  | Some a, None | None, Some a ->
    if both && not a then Some false else if not both && a then Some true else None
  | _, _ -> None

let rec known (fuel:nat) (x r:expr) : option bool =
  if fuel = 0 then None else
  match M.singleton r with
  | Some y ->
    if x = y || (Q.view x = Q.Empty && Q.view y = Q.Empty) then Some true else None
  | None ->
    (match S.view r with
     | S.Empty -> Some false
     | S.Full -> Some true
     | S.Epsilon -> if Q.view x = Q.Empty then Some true else None
     | S.Star _ | S.Option _ -> if Q.view x = Q.Empty then Some true else None
     | S.Union a b -> combine false (known (fuel - 1) x a) (known (fuel - 1) x b)
     | S.Inter a b -> combine true (known (fuel - 1) x a) (known (fuel - 1) x b)
     | S.Complement a ->
       (match known (fuel - 1) x a with Some b -> Some (not b) | _ -> None)
     | S.Concat a b ->
       let z = Q.empty_expr (get_sort x) in
       if known (fuel - 1) z a = Some true && known (fuel - 1) x b = Some true
       then Some true
       else if known (fuel - 1) x a = Some true && known (fuel - 1) z b = Some true
       then Some true else None
     | _ -> None)

let rewrite (e:expr) : option expr =
  match M.view e with
  | M.Member x r ->
    (match known 4 x r with
     | Some b -> Some (C.truth b)
     | None ->
       (match choice_view r with
        | Some (p, a, b) ->
          (match M.singleton a, M.singleton b with
           | Some y, Some z -> Some (C.equal x (choice p y z))
           | _, _ -> None)
        | None ->
          (match S.view r with
           | S.Concat a b ->
             if Q.view x = Q.Empty then
               Some (M.connective true [simple_member x a; simple_member x b])
             else (match M.singleton a, M.singleton b with
               | Some y, _ -> if S.view b = S.Full then Some (C.predicate C.op_prefix y x) else None
               | _, Some y -> if S.view a = S.Full then Some (C.predicate C.op_suffix y x) else None
               | _, _ -> None)
           | S.Option a ->
             Some (choice (empty_test x) (C.truth true) (M.member x a))
           | S.Union a b ->
             if S.view a = S.Epsilon then
               Some (choice (empty_test x) (C.truth true) (M.member x b))
             else if S.view b = S.Epsilon then
               Some (choice (empty_test x) (C.truth true) (M.member x a))
             else None
           | _ -> None)))
  | _ -> None
let check (x y:expr) =
  Some? (expression_budget 512 x) && Some? (expression_budget 512 y) &&
  D.scoped [] x && D.scoped [] y && get_sort x = bool_sort && get_sort y = bool_sort &&
  (rewrite x = Some (M.strip y) || rewrite y = Some (M.strip x))

let integer_equality (e:expr) =
  match e with
  | App _ [x; y] ->
    if get_sort x = Q.int_sort && get_sort y = Q.int_sort && e = C.equal x y
    then Some (x, y) else None
  | _ -> None
let boolean_meaning (integer:expr -> GTot int) (boolean:expr -> GTot bool) (e:expr) : GTot bool =
  match choice_view e with
  | Some (p, x, y) ->
    if get_sort x = bool_sort then (if boolean p then boolean x else boolean y) else boolean e
  | _ -> (match integer_equality e with Some (x, y) -> integer x = integer y | _ -> boolean e)
let model (#a:eqtype) (word:expr -> GTot (list a)) (element:expr -> GTot a)
    (integer:expr -> GTot int) (language:expr -> GTot (R.lang a))
    (boolean:expr -> GTot bool) : GTot prop =
  M.model word language boolean /\ C.model word element integer boolean /\
  (forall e. boolean e == boolean_meaning integer boolean e) /\
  (forall e. match choice_view e with
    | Some (p, x, y) ->
      (Q.sequence_sort (get_sort x) ==> word e == (if boolean p then word x else word y)) /\
      (S.regex_sort (get_sort x) ==> language e == (if boolean p then language x else language y))
    | None -> True)

val lemma_rewrite (#a:eqtype) (word:expr -> GTot (list a)) (element:expr -> GTot a)
    (integer:expr -> GTot int) (language:expr -> GTot (R.lang a))
    (boolean:expr -> GTot bool) (e out:expr)
  : Lemma (requires model word element integer language boolean /\ rewrite e == Some out)
          (ensures boolean e == boolean out)
val lemma_check_values (#a:eqtype) (word:expr -> GTot (list a)) (element:expr -> GTot a)
    (integer:expr -> GTot int) (language:expr -> GTot (R.lang a))
    (boolean:expr -> GTot bool) (x y:expr)
  : Lemma (requires model word element integer language boolean /\ check x y)
          (ensures boolean x == boolean y)
val lemma_check (#a:eqtype) (#base:sort -> Type0) (sigma:V.signature)
    (i:V.interpretation base sigma) (rho:V.environment base sigma [])
    (project:(s:sort -> V.value base sigma s -> GTot bool))
    (word:expr -> GTot (list a)) (element:expr -> GTot a) (integer:expr -> GTot int)
    (language:expr -> GTot (R.lang a)) (boolean:expr -> GTot bool) (x y:expr)
  : Lemma (requires check x y /\ model word element integer language boolean /\
      (forall e. D.scoped [] e /\ get_sort e == bool_sort ==>
        boolean e == C.typed_boolean sigma i rho project e) /\
      (forall (u v:V.value base sigma bool_sort).
        project bool_sort u == project bool_sort v ==> u == v))
    (ensures V.evaluate sigma i [] rho x == V.evaluate sigma i [] rho y)
