module Z3.Seq.SearchDispatch

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

open Z3.Ast.Syntax
module S = Z3.Seq.RewriteDispatch
module C = Z3.Seq.ScalarDispatch
module G = Z3.Seq.GroundDispatch
module J = Z3.Seq.Search
module Q = Z3.Seq.Semantics
module D = Z3.Ast.Scope
module V = Z3.Datatype.Value
module L = FStar.List.Tot

let op_index = 424
let op_last = 425
let index (x y i:expr) =
  let s = get_sort x in
  App (S.decl op_index (S.seq_name s "str.indexof" "seq.indexof") [s; s; S.int_sort] S.int_sort) [x; y; i]
let index_zero (x y:expr) =
  let s = get_sort x in
  App (S.decl op_index (S.seq_name s "str.indexof" "seq.indexof") [s; s] S.int_sort) [x; y]
let last (x y:expr) =
  let s = get_sort x in
  App (S.decl op_last "seq.last_indexof" [s; s] S.int_sort) [x; y]
type shape =
  | Index : expr -> expr -> expr -> shape
  | Last : expr -> expr -> shape
  | Other
let view (e:expr) =
  match e with
  | App _ [x; y] ->
    if not (S.sequence_sort (get_sort x)) || get_sort x <> get_sort y then Other
    else if e = index_zero x y then Index x y (C.numeral 0)
    else if e = last x y then Last x y else Other
  | App _ [x; y; i] ->
    if S.sequence_sort (get_sort x) && get_sort x = get_sort y &&
       get_sort i = S.int_sort && e = index x y i then Index x y i else Other
  | _ -> Other
let normalize (e:expr) =
  match view e with Index x y i -> index x y i | _ -> e
let canonical_character (e:expr) =
  match e with
  | App f [] ->
    (match f.int_params with [n] -> G.valid_character n && e = G.character n | _ -> false)
  | _ -> false
let word (xs:list expr) = L.for_all canonical_character xs
let past_extract (x i:expr) =
  match S.view x, S.number i with
  | S.Extract _ _ n, Some k ->
    (match S.number n with Some m -> k > (if m > 0 then m else 0) | _ -> false)
  | _ -> false
let value (e:expr) : option int =
  match view e with
  | Index x y i ->
    (match S.number i with
     | None -> None
     | Some k ->
       if k < 0 || past_extract x i then Some (-1)
       else if x = y then Some (if k = 0 then 0 else -1)
       else if k = 0 && S.view y = S.Empty then Some 0
       else (match G.evaluate 16 x, G.evaluate 16 y with
         | Some xs, Some ys ->
           if Q.len xs < Q.len ys then Some (-1)
           else if word xs && word ys then Some (J.index xs ys k) else None
         | _ -> None))
  | Last x y ->
    if x = y then Some 0
    else (match G.evaluate 16 x, G.evaluate 16 y with
      | Some xs, Some ys ->
        if Q.len xs < Q.len ys then Some (-1)
        else if word xs && word ys then Some (J.last xs ys) else None
      | _ -> None)
  | _ -> S.number e
let length_target (x y:expr) =
  match view x with Last s t -> S.view t = S.Empty && y = C.length s | _ -> false
let check (x y:expr) =
  Some? (expression_budget 512 x) && Some? (expression_budget 512 y) &&
  D.scoped [] x && D.scoped [] y && get_sort x = S.int_sort && get_sort y = S.int_sort &&
  (normalize x = normalize y || length_target x y || length_target y x ||
   (Some? (value x) && value x = value y))

let meaning (#a:Type) (v:expr -> GTot (Q.seq a))
    (integer:expr -> GTot int) (e:expr) : GTot int =
  match view e with
  | Index x y i -> J.semantic_index (v x) (v y) (integer i)
  | Last x y -> J.semantic_last (v x) (v y)
  | _ -> integer e
let alphabet (#a:eqtype) (element:expr -> GTot a) : GTot prop =
  forall x y. canonical_character x /\ canonical_character y /\
              element x == element y ==> x == y
let model (#a:eqtype) (v:expr -> GTot (Q.seq a)) (element:expr -> GTot a)
    (integer:expr -> GTot int) (boolean:expr -> GTot bool) : GTot prop =
  G.model v element integer boolean /\ alphabet element /\
  (forall e. integer e == meaning v integer e)

val lemma_value (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (e:expr) (n:int)
  : Lemma (requires model v element integer boolean /\ value e == Some n)
          (ensures integer e == n)
val lemma_check_values (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (x y:expr)
  : Lemma (requires model v element integer boolean /\ check x y)
          (ensures integer x == integer y)
val lemma_check (#a:eqtype) (#base:sort -> Type0) (sigma:V.signature)
    (i:V.interpretation base sigma) (rho:V.environment base sigma [])
    (sequence:expr -> GTot (Q.seq a)) (element:expr -> GTot a)
    (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (project:(s:sort -> V.value base sigma s -> GTot int)) (x y:expr)
  : Lemma (requires check x y /\ model sequence element integer boolean /\
      (forall e. D.scoped [] e /\ get_sort e == S.int_sort ==>
        integer e == C.typed_integer sigma i rho project e) /\
      (forall (s:sort) (u v:V.value base sigma s).
        s == S.int_sort /\ project s u == project s v ==> u == v))
    (ensures V.evaluate sigma i [] rho x == V.evaluate sigma i [] rho y)
