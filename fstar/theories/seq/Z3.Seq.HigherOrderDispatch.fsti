module Z3.Seq.HigherOrderDispatch

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

open Z3.Ast.Syntax
open Z3.Ast.Tags
module S = Z3.Seq.RewriteDispatch
module C = Z3.Seq.ScalarDispatch
module T = Z3.Seq.TraversalDispatch
module Q = Z3.Seq.Semantics
module D = Z3.Ast.Scope
module V = Z3.Datatype.Value
module L = FStar.List.Tot

let sequence_sort = SortApp SeqSymbol [S.int_sort]
let unary_sort = ArraySort [S.int_sort] S.int_sort
let binary_sort = ArraySort [S.int_sort; S.int_sort] S.int_sort
let mapping (f x:expr) =
  App (S.decl 434 "seq.map" [unary_sort; sequence_sort] sequence_sort) [f; x]
let indexed (f k x:expr) =
  App (S.decl 435 "seq.mapi" [binary_sort; S.int_sort; sequence_sort] sequence_sort) [f; k; x]
let folding (f init x:expr) =
  App (S.decl 436 "seq.fold_left" [binary_sort; S.int_sort; sequence_sort] S.int_sort) [f; init; x]
let selection (f:expr) (xs:list expr) =
  App (S.decl op_select "select" (get_sort f :: L.map get_sort xs) S.int_sort) (f :: xs)
let unit (x:expr) =
  App (S.decl op_seq_unit "seq.unit" [S.int_sort] sequence_sort) [x]

type shape =
  | Map : expr -> expr -> shape
  | Mapi : expr -> expr -> expr -> shape
  | Fold : expr -> expr -> expr -> shape
  | Other
let view (e:expr) =
  match e with
  | App _ [f; x] ->
    if get_sort f = unary_sort && get_sort x = sequence_sort && e = mapping f x
    then Map f x else Other
  | App _ [f; k; x] ->
    if get_sort f <> binary_sort || get_sort k <> S.int_sort || get_sort x <> sequence_sort
    then Other
    else if e = indexed f k x then Mapi f k x
    else if e = folding f k x then Fold f k x else Other
  | _ -> Other
type application =
  | Unary : expr -> expr -> application
  | Binary : expr -> expr -> expr -> application
  | ApplicationOther
let application_view (e:expr) =
  match e with
  | App _ [f; x] ->
    if get_sort f = unary_sort && get_sort x = S.int_sort && e = selection f [x]
    then Unary f x else ApplicationOther
  | App _ [f; x; y] ->
    if get_sort f = binary_sort && get_sort x = S.int_sort && get_sort y = S.int_sort &&
       e = selection f [x; y] then Binary f x y else ApplicationOther
  | _ -> ApplicationOther

let rewrite (e:expr) : option expr =
  match view e with
  | Map f x ->
    (match S.view x with
     | S.Empty -> Some (S.empty_expr sequence_sort)
     | S.Unit y -> if get_sort y = S.int_sort then Some (unit (selection f [y])) else None
     | S.Concat [a; b] ->
       if get_sort a = sequence_sort && get_sort b = sequence_sort
       then Some (S.concat_expr sequence_sort [mapping f a; mapping f b]) else None
     | _ -> None)
  | Mapi f k x ->
    (match S.view x with
     | S.Empty -> Some (S.empty_expr sequence_sort)
     | S.Unit y ->
       if get_sort y = S.int_sort then Some (unit (selection f [k; y])) else None
     | _ -> None)
  | Fold f init x ->
    (match S.view x with
     | S.Empty -> Some init
     | S.Unit y -> if get_sort y = S.int_sort then Some (selection f [init; y]) else None
     | _ -> None)
  | Other ->
    (match C.integer_view e with
     | C.Length x ->
       (match view x with Map _ a | Mapi _ _ a -> Some (C.length a) | _ -> None)
     | _ ->
       (match S.view e with
        | S.Extract x i n ->
          (match view x with
           | Map f a -> Some (mapping f (T.extract a i n))
           | Mapi f k a -> Some (indexed f (C.sum [k; i]) (T.extract a i n))
           | _ -> None)
        | _ -> None))
let check (x y:expr) =
  Some? (expression_budget 512 x) && Some? (expression_budget 512 y) &&
  D.scoped [] x && D.scoped [] y && get_sort x = get_sort y &&
  (get_sort x = sequence_sort || get_sort x = S.int_sort) &&
  (rewrite x = Some y || rewrite y = Some x)

let sequence_meaning (v:expr -> GTot (Q.seq int)) (integer:expr -> GTot int)
    (unary:expr -> int -> int) (binary:expr -> int -> int -> int) (e:expr)
  : GTot (Q.seq int) =
  match view e with
  | Map f x -> Q.map (unary f) (v x)
  | Mapi f k x -> Q.mapi (binary f) (integer k) (v x)
  | _ -> v e
let integer_meaning (v:expr -> GTot (Q.seq int)) (integer:expr -> GTot int)
    (unary:expr -> int -> int) (binary:expr -> int -> int -> int) (e:expr) : GTot int =
  match view e with
  | Fold f init x -> Q.fold_left (binary f) (integer init) (v x)
  | _ ->
    (match application_view e with
     | Unary f x -> unary f (integer x)
     | Binary f x y -> binary f (integer x) (integer y)
     | _ -> integer e)
let model (v:expr -> GTot (Q.seq int)) (integer:expr -> GTot int)
    (boolean:expr -> GTot bool) (unary:expr -> int -> int) (binary:expr -> int -> int -> int)
  : GTot prop =
  C.model v integer integer boolean /\
  (forall e. v e == sequence_meaning v integer unary binary e) /\
  (forall e. integer e == integer_meaning v integer unary binary e)

val lemma_rewrite (v:expr -> GTot (Q.seq int)) (integer:expr -> GTot int)
    (boolean:expr -> GTot bool) (unary:expr -> int -> int) (binary:expr -> int -> int -> int)
    (e out:expr)
  : Lemma (requires model v integer boolean unary binary /\ rewrite e == Some out)
          (ensures get_sort out == get_sort e /\
            (get_sort e == sequence_sort ==> v e == v out) /\
            (get_sort e == S.int_sort ==> integer e == integer out))
val lemma_check_values (v:expr -> GTot (Q.seq int)) (integer:expr -> GTot int)
    (boolean:expr -> GTot bool) (unary:expr -> int -> int) (binary:expr -> int -> int -> int)
    (x y:expr)
  : Lemma (requires model v integer boolean unary binary /\ check x y)
          (ensures (get_sort x == sequence_sort ==> v x == v y) /\
                   (get_sort x == S.int_sort ==> integer x == integer y))
val lemma_check (#base:sort -> Type0) (sigma:V.signature)
    (i:V.interpretation base sigma) (rho:V.environment base sigma [])
    (sequence_project:(s:sort -> V.value base sigma s -> GTot (Q.seq int)))
    (integer_project:(s:sort -> V.value base sigma s -> GTot int))
    (boolean:expr -> GTot bool) (unary:expr -> int -> int) (binary:expr -> int -> int -> int)
    (x y:expr)
  : Lemma (requires check x y /\
      model (S.typed_sequence sigma i rho sequence_project)
        (C.typed_integer sigma i rho integer_project) boolean unary binary /\
      (forall (s:sort) (a b:V.value base sigma s).
        (s == sequence_sort /\ sequence_project s a == sequence_project s b ==>
          a == b) /\
        (s == S.int_sort /\ integer_project s a == integer_project s b ==>
          a == b)))
    (ensures V.evaluate sigma i [] rho x == V.evaluate sigma i [] rho y)
