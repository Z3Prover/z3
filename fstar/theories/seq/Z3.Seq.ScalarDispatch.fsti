module Z3.Seq.ScalarDispatch

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

open Z3.Ast.Syntax
open Z3.Ast.Tags
module S = Z3.Seq.RewriteDispatch
module Q = Z3.Seq.Semantics
module D = Z3.Ast.Scope
module V = Z3.Datatype.Value
module L = FStar.List.Tot

let op_contains = 419
let op_prefix = 420
let op_suffix = 421
let numeral (n:int) =
  App { (S.decl op_num_rational "Int" [] S.int_sort) with int_params = [n; 1] } []
let length (x:expr) =
  let s = get_sort x in
  App (S.decl S.op_seq_length (S.seq_name s "str.len" "seq.len") [s] S.int_sort) [x]
let sum (xs:list expr) =
  let tag = match xs with [_; _] -> op_plus | _ -> op_arith_add in
  App (S.decl tag "+" (L.map (fun _ -> S.int_sort) xs) S.int_sort) xs
let negate (x:expr) =
  App (S.decl op_arith_sub "-" [S.int_sort] S.int_sort) [x]
let subtract (x y:expr) =
  App (S.decl op_arith_sub "-" [S.int_sort; S.int_sort] S.int_sort) [x; y]
let truth (b:bool) =
  App (S.decl (if b then op_true else op_false) (if b then "true" else "false") [] bool_sort) []
let equal (x y:expr) =
  App (S.decl op_eq "=" [get_sort x; get_sort y] bool_sort) [x; y]
let predicate (tag:int) (x y:expr) =
  let s = get_sort x in
  let name = if tag = op_contains then S.seq_name s "str.contains" "seq.contains"
             else if tag = op_prefix then S.seq_name s "str.prefixof" "seq.prefixof"
             else S.seq_name s "str.suffixof" "seq.suffixof" in
  App (S.decl tag name [s; s] bool_sort) [x; y]

type integer_shape =
  | Length : expr -> integer_shape
  | Sum : list expr -> integer_shape
  | Product : expr -> expr -> integer_shape
  | Negate : expr -> integer_shape
  | Difference : expr -> expr -> integer_shape
  | IntegerOther

let integer_view (e:expr) : integer_shape =
  match e with
  | App _ xs ->
    if (match xs with [x] -> S.length_of e x | _ -> false)
    then (match xs with [x] -> Length x | _ -> IntegerOther)
    else if e = sum xs &&
       S.same_sorts S.int_sort xs then Sum xs
    else (match xs with
      | [x] ->
        if get_sort x = S.int_sort && e = negate x then Negate x else IntegerOther
      | [x; y] ->
        if get_sort x = S.int_sort && get_sort y = S.int_sort &&
           e = S.multiply_expr x y then Product x y
        else if get_sort x = S.int_sort && get_sort y = S.int_sort &&
                e = subtract x y then Difference x y else IntegerOther
      | _ -> IntegerOther)
  | _ -> IntegerOther

type boolean_shape =
  | Constant : bool -> boolean_shape
  | Equal : expr -> expr -> boolean_shape
  | Contains : expr -> expr -> boolean_shape
  | Prefix : expr -> expr -> boolean_shape
  | Suffix : expr -> expr -> boolean_shape
  | BooleanOther

let boolean_view (e:expr) : boolean_shape =
  if e = truth true then Constant true else if e = truth false then Constant false
  else match e with
  | App _ [x; y] ->
    if not (S.sequence_sort (get_sort x)) || get_sort x <> get_sort y then BooleanOther
    else if e = equal x y then Equal x y
    else if e = predicate op_contains x y then Contains x y
    else if e = predicate op_prefix x y then Prefix x y
    else if e = predicate op_suffix x y then Suffix x y
    else BooleanOther
  | _ -> BooleanOther

let rewrite_integer (e:expr) : option expr =
  match integer_view e with
  | Length x ->
    (match S.view x with
     | S.Empty -> Some (numeral 0)
     | S.Unit _ -> Some (numeral 1)
     | S.Concat xs -> Some (sum (L.map length xs))
     | S.Power y k ->
       (match S.number k with
        | Some n -> if n >= 0 then Some (S.multiply_expr k (length y)) else None
        | _ -> None)
     | _ -> None)
  | _ -> None

let rewrite_flattened_length (e:expr) : option expr =
  match integer_view e with
  | Length x ->
    (match S.view x with
     | S.Concat xs -> Some (sum (L.map length (S.flatten 512 xs)))
     | _ -> None)
  | _ -> None

let rewrite_boolean (e:expr) : option expr =
  match boolean_view e with
  | Contains x y ->
    if S.view y = S.Empty || x = y then Some (truth true)
    else if S.view x = S.Empty then Some (equal y x)
    else (match S.view y with
      | S.Extract z _ _ -> if x = z then Some (truth true) else None
      | _ -> None)
  | Prefix x y | Suffix x y ->
    if S.view x = S.Empty || x = y then Some (truth true)
    else if S.view y = S.Empty then Some (equal x y)
    else (match S.view x with
      | S.Replace a p r ->
        if a = r && p = y then
          Some (predicate (if Prefix? (boolean_view e) then op_prefix else op_suffix) a y)
        else None
      | _ -> None)
  | _ -> None

let rewrite (e:expr) =
  if get_sort e = S.int_sort then rewrite_integer e
  else if get_sort e = bool_sort then rewrite_boolean e else None
let base_check (x y:expr) =
  rewrite x = Some y || rewrite y = Some x ||
  (Some? (rewrite x) && rewrite x = rewrite y)
let check (x y:expr) =
  Some? (expression_budget 512 x) && Some? (expression_budget 512 y) &&
  D.scoped [] x && D.scoped [] y && get_sort x = get_sort y &&
  (get_sort x = S.int_sort || get_sort x = bool_sort) &&
  (base_check x y || rewrite_flattened_length x = Some y ||
   rewrite_flattened_length y = Some x ||
   (Some? (rewrite_flattened_length x) && rewrite_flattened_length x = rewrite_flattened_length y))

let rec sum_values (integer:expr -> GTot int) (xs:list expr) : GTot int =
  match xs with [] -> 0 | x :: rest -> integer x + sum_values integer rest
let integer_meaning (#a:Type) (v:expr -> GTot (Q.seq a))
    (integer:expr -> GTot int) (e:expr) : GTot int =
  match S.number e with
  | Some n -> n
  | None ->
    (match integer_view e with
     | Length x -> Q.len (v x)
     | Sum xs -> sum_values integer xs
     | Product x y -> integer x * integer y
     | Negate x -> - (integer x)
     | Difference x y -> integer x - integer y
     | IntegerOther -> integer e)
let boolean_meaning (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (boolean:expr -> GTot bool) (e:expr) : GTot bool =
  match boolean_view e with
  | Constant b -> b
  | Equal x y -> v x = v y
  | Contains x y -> Q.semantic_contains (v x) (v y)
  | Prefix x y -> Q.semantic_prefix (v x) (v y)
  | Suffix x y -> Q.semantic_suffix (v x) (v y)
  | BooleanOther -> boolean e
let model (#a:eqtype) (v:expr -> GTot (Q.seq a)) (element:expr -> GTot a)
    (integer:expr -> GTot int) (boolean:expr -> GTot bool) : GTot prop =
  S.model v element integer /\
  (forall e. integer e == integer_meaning v integer e) /\
  (forall e. boolean e == boolean_meaning v boolean e)

val lemma_rewrite_integer (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (e out:expr)
  : Lemma (requires model v element integer boolean /\ rewrite_integer e == Some out)
          (ensures integer e == integer out)
val lemma_rewrite_flattened_length (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (e out:expr)
  : Lemma (requires model v element integer boolean /\ rewrite_flattened_length e == Some out)
          (ensures get_sort e == S.int_sort /\ integer e == integer out)
val lemma_rewrite_boolean (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (e out:expr)
  : Lemma (requires model v element integer boolean /\ rewrite_boolean e == Some out)
          (ensures boolean e == boolean out)
val lemma_check_scalar (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (x y:expr)
  : Lemma (requires model v element integer boolean /\ check x y)
          (ensures (get_sort x == S.int_sort ==> integer x == integer y) /\
                   (get_sort x == bool_sort ==> boolean x == boolean y))

let typed_integer (#base:sort -> Type0) (sigma:V.signature)
    (i:V.interpretation base sigma) (rho:V.environment base sigma [])
    (project:(s:sort -> V.value base sigma s -> GTot int)) (e:expr) : GTot int =
  if D.scoped [] e then project (get_sort e) (V.evaluate sigma i [] rho e) else 0
let typed_boolean (#base:sort -> Type0) (sigma:V.signature)
    (i:V.interpretation base sigma) (rho:V.environment base sigma [])
    (project:(s:sort -> V.value base sigma s -> GTot bool)) (e:expr) : GTot bool =
  if D.scoped [] e then project (get_sort e) (V.evaluate sigma i [] rho e) else false

val lemma_check (#a:eqtype) (#base:sort -> Type0) (sigma:V.signature)
    (i:V.interpretation base sigma) (rho:V.environment base sigma [])
    (sequence:expr -> GTot (Q.seq a)) (element:expr -> GTot a)
    (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (integer_project:(s:sort -> V.value base sigma s -> GTot int))
    (boolean_project:(s:sort -> V.value base sigma s -> GTot bool)) (x y:expr)
  : Lemma (requires check x y /\ model sequence element integer boolean /\
      (forall e. D.scoped [] e /\ get_sort e == S.int_sort ==>
        integer e == typed_integer sigma i rho integer_project e) /\
      (forall e. D.scoped [] e /\ get_sort e == bool_sort ==>
        boolean e == typed_boolean sigma i rho boolean_project e) /\
      (forall (s:sort) (u v:V.value base sigma s).
        s == S.int_sort /\ integer_project s u == integer_project s v ==> u == v) /\
      (forall (s:sort) (u v:V.value base sigma s).
        s == bool_sort /\ boolean_project s u == boolean_project s v ==> u == v))
    (ensures V.evaluate sigma i [] rho x == V.evaluate sigma i [] rho y)
