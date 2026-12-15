module Z3.Seq.BoundaryDispatch

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

open Z3.Ast.Syntax
open Z3.Ast.Tags
module S = Z3.Seq.RewriteDispatch
module C = Z3.Seq.ScalarDispatch
module T = Z3.Seq.TraversalDispatch
module H = Z3.Seq.ConditionalDispatch
module Q = Z3.Seq.Semantics
module D = Z3.Ast.Scope
module V = Z3.Datatype.Value
module L = FStar.List.Tot

type comparison = | Le | Lt | Ge
let relation (kind:comparison) (x y:expr) =
  let tag, name = match kind with
    | Le -> op_arith_le, "<="
    | Lt -> op_arith_lt, "<"
    | Ge -> op_arith_ge, ">=" in
  App (S.decl tag name [S.int_sort; S.int_sort] bool_sort) [x; y]
let junction (all:bool) (xs:list expr) =
  App (S.decl (if all then op_and else op_or) (if all then "and" else "or")
         (L.map (fun _ -> bool_sort) xs) bool_sort) xs
type boolean_shape =
  | Compare : comparison -> expr -> expr -> boolean_shape
  | IntegerEqual : expr -> expr -> boolean_shape
  | Junction : bool -> list expr -> boolean_shape
  | BooleanOther
let boolean_view (e:expr) =
  match e with
  | App _ xs ->
    if S.same_sorts bool_sort xs && e = junction true xs then Junction true xs
    else if S.same_sorts bool_sort xs && e = junction false xs then Junction false xs
    else (match xs with
      | [x; y] ->
        if get_sort x <> S.int_sort || get_sort y <> S.int_sort then BooleanOther
        else if e = relation Le x y then Compare Le x y
        else if e = relation Lt x y then Compare Lt x y
        else if e = relation Ge x y then Compare Ge x y
        else if e = C.equal x y then IntegerEqual x y else BooleanOther
      | _ -> BooleanOther)
  | _ -> BooleanOther

let trim (x n:expr) : option nat =
  match C.integer_view n with
  | C.Difference len k ->
    if S.length_of len x then
      (match S.number k with Some j -> if j >= 0 then Some j else None | _ -> None)
    else None
  | C.Sum [a; b] ->
    if S.length_of a x then
      (match S.number b with Some j -> if j <= 0 then Some (-j) else None | _ -> None)
    else if S.length_of b x then
      (match S.number a with Some j -> if j <= 0 then Some (-j) else None | _ -> None)
    else None
  | _ -> None

let nested (x i n:expr) : option expr =
  match S.view x with
  | S.Extract a p m ->
    if S.zero i then
      (match trim a m, trim x n with
       | Some k, Some _ ->
         if S.zero p then
           Some (T.extract a i (C.subtract m (C.subtract (C.length x) n)))
         else if S.number p = Some k then
           Some (T.extract a p
             (C.sum [C.subtract (C.length a) p; C.subtract n (C.length x)]))
         else None
       | _ -> None)
    else
      (match S.number p, S.number i, trim x n with
       | Some p0, Some i0, Some j ->
         if p0 < 0 || i0 < 0 || i0 <> j then None
         else if trim a m = Some p0 then
           Some (T.extract a (C.sum [p; i]) (C.subtract m i))
         else (match S.number m with
           | Some m0 ->
             if m0 >= 0 && i0 <= m0 then
               Some (T.extract a (C.sum [i; p]) (C.subtract m i))
             else None
           | _ -> None)
       | _ -> None)
  | _ -> None
let two_units (x i n:expr) =
  if not (S.zero i) then None else
  match S.view x with
  | S.Concat [a; b] ->
    if S.Unit? (S.view a) && S.Unit? (S.view b) then
      Some (H.choose (relation Ge n (C.numeral 2)) x
        (H.choose (relation Ge n (C.numeral 1)) a (S.empty_expr (get_sort x))))
    else None
  | _ -> None
let rewrite_sequence (e:expr) =
  match S.view e with
  | S.Extract x i n ->
    (match nested x i n with Some out -> Some out | _ -> two_units x i n)
  | _ -> None
let rewrite_integer (e:expr) =
  match C.integer_view e with
  | C.Length x ->
    (match S.view x with
     | S.Extract a i n ->
       (match S.number n with
        | Some k ->
          if S.zero i && k >= 0 then
            Some (H.choose (relation Le (C.length a) n) (C.length a) n)
          else None
        | _ -> None)
     | _ -> None)
  | _ -> None
let empty_equality (x empty:expr) =
  let zero = C.numeral 0 in
  match S.view x with
  | S.Extract a i n ->
    Some (junction false [relation Lt i zero; C.equal a empty;
      relation Le n zero; relation Le (C.length a) i])
  | S.At a i ->
    Some (junction false [relation Le (C.length a) i; relation Lt i zero])
  | S.Power a n -> Some (junction false [relation Le n zero; C.equal a empty])
  | _ -> None
let rewrite_boolean (e:expr) =
  match C.boolean_view e with
  | C.Equal x y ->
    if S.view y = S.Empty then empty_equality x y
    else (match S.view x, S.view y with
      | S.Power a n, S.Power b m ->
        if a = b then
          let zero = C.numeral 0 in
          Some (junction false [C.equal a (S.empty_expr (get_sort a));
            junction true [relation Le n zero; relation Le m zero];
            junction true [relation Lt zero n; relation Lt zero m; C.equal n m]])
        else None
      | _ -> None)
  | _ -> None
let rewrite (e:expr) =
  if S.sequence_sort (get_sort e) then rewrite_sequence e
  else if get_sort e = S.int_sort then rewrite_integer e
  else if get_sort e = bool_sort then rewrite_boolean e else None
let check (x y:expr) =
  Some? (expression_budget 512 x) && Some? (expression_budget 512 y) &&
  D.scoped [] x && D.scoped [] y && get_sort x = get_sort y &&
  (S.sequence_sort (get_sort x) || get_sort x = S.int_sort || get_sort x = bool_sort) &&
  (rewrite x = Some y || rewrite y = Some x ||
   (Some? (rewrite x) && rewrite x = rewrite y))

let rec all_values (boolean:expr -> GTot bool) (xs:list expr) : GTot bool =
  match xs with [] -> true | x :: rest -> boolean x && all_values boolean rest
let rec any_values (boolean:expr -> GTot bool) (xs:list expr) : GTot bool =
  match xs with [] -> false | x :: rest -> boolean x || any_values boolean rest
let boolean_meaning (integer:expr -> GTot int) (boolean:expr -> GTot bool) (e:expr)
  : GTot bool =
  match boolean_view e with
  | Compare Le x y -> integer x <= integer y
  | Compare Lt x y -> integer x < integer y
  | Compare Ge x y -> integer x >= integer y
  | IntegerEqual x y -> integer x = integer y
  | Junction true xs -> all_values boolean xs
  | Junction false xs -> any_values boolean xs
  | BooleanOther -> boolean e
let integer_meaning (integer:expr -> GTot int) (boolean:expr -> GTot bool) (e:expr)
  : GTot int =
  if get_sort e = S.int_sort then
    match H.conditional e with
    | Some (condition, x, y) -> if boolean condition then integer x else integer y
    | _ -> integer e
  else integer e
let model (#a:eqtype) (v:expr -> GTot (Q.seq a)) (element:expr -> GTot a)
    (integer:expr -> GTot int) (boolean:expr -> GTot bool) : GTot prop =
  C.model v element integer boolean /\
  (forall e. v e == H.sequence_meaning v boolean e) /\
  (forall e. integer e == integer_meaning integer boolean e) /\
  (forall e. boolean e == boolean_meaning integer boolean e)

val lemma_rewrite_values (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (e out:expr)
  : Lemma (requires model v element integer boolean /\ rewrite e == Some out)
          (ensures get_sort out == get_sort e /\
            (S.sequence_sort (get_sort e) ==> v e == v out) /\
            (get_sort e == S.int_sort ==> integer e == integer out) /\
            (get_sort e == bool_sort ==> boolean e == boolean out))
val lemma_check_values (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (x y:expr)
  : Lemma (requires model v element integer boolean /\ check x y)
          (ensures (S.sequence_sort (get_sort x) ==> v x == v y) /\
            (get_sort x == S.int_sort ==> integer x == integer y) /\
            (get_sort x == bool_sort ==> boolean x == boolean y))
val lemma_check (#a:eqtype) (#base:sort -> Type0) (sigma:V.signature)
    (i:V.interpretation base sigma) (rho:V.environment base sigma [])
    (sequence_project:(s:sort -> V.value base sigma s -> GTot (Q.seq a)))
    (integer_project:(s:sort -> V.value base sigma s -> GTot int))
    (boolean_project:(s:sort -> V.value base sigma s -> GTot bool))
    (element:expr -> GTot a) (x y:expr)
  : Lemma (requires check x y /\
      model (S.typed_sequence sigma i rho sequence_project) element
        (C.typed_integer sigma i rho integer_project)
        (C.typed_boolean sigma i rho boolean_project) /\
      (forall (s:sort) (u v:V.value base sigma s).
        S.sequence_sort s /\ sequence_project s u == sequence_project s v ==> u == v) /\
      (forall (s:sort) (u v:V.value base sigma s).
        s == S.int_sort /\ integer_project s u == integer_project s v ==> u == v) /\
      (forall (s:sort) (u v:V.value base sigma s).
        s == bool_sort /\ boolean_project s u == boolean_project s v ==> u == v))
    (ensures V.evaluate sigma i [] rho x == V.evaluate sigma i [] rho y)
