module Z3.Seq.ElementDispatch

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

open Z3.Ast.Syntax
open Z3.Ast.Tags
module S = Z3.Seq.RewriteDispatch
module C = Z3.Seq.ScalarDispatch
module G = Z3.Seq.GroundDispatch
module H = Z3.Seq.ConditionalDispatch
module Q = Z3.Seq.Semantics
module D = Z3.Ast.Scope
module V = Z3.Datatype.Value
module L = FStar.List.Tot

type accessor = | Public | Interpreted | Uninterpreted
let nth (kind:accessor) (x i:expr) =
  let tag, name =
    match kind with
    | Public -> 426, "seq.nth"
    | Interpreted -> 427, "seq.nth_i"
    | Uninterpreted -> 428, "seq.nth_u" in
  App (S.decl tag name [get_sort x; S.int_sort] (S.element_sort (get_sort x))) [x; i]
let view (e:expr) : option (accessor & expr & expr) =
  match e with
  | App _ [x; i] ->
    if not (S.sequence_sort (get_sort x)) || get_sort i <> S.int_sort then None
    else if e = nth Public x i then Some (Public, x, i)
    else if e = nth Interpreted x i then Some (Interpreted, x, i)
    else if e = nth Uninterpreted x i then Some (Uninterpreted, x, i)
    else None
  | _ -> None

let negation (x:expr) =
  App (S.decl op_not "not" [bool_sort] bool_sort) [x]
let conjunction (x y:expr) =
  App (S.decl op_and "and" [bool_sort; bool_sort] bool_sort) [x; y]
let compare (ge:bool) (x y:expr) =
  App (S.decl (if ge then op_arith_ge else op_arith_le)
              (if ge then ">=" else "<=") [S.int_sort; S.int_sort] bool_sort) [x; y]
let less (x y:expr) =
  App (S.decl op_arith_lt "<" [S.int_sort; S.int_sort] bool_sort) [x; y]
let guard (x i:expr) =
  conjunction (compare true i (C.numeral 0)) (negation (compare false (C.length x) i))
type boolean_shape =
  | Not : expr -> boolean_shape
  | And : expr -> expr -> boolean_shape
  | Ge : expr -> expr -> boolean_shape
  | Le : expr -> expr -> boolean_shape
  | Lt : expr -> expr -> boolean_shape
  | BooleanOther
let boolean_view (e:expr) : boolean_shape =
  match e with
  | App _ [x] ->
    if get_sort x = bool_sort && e = negation x then Not x else BooleanOther
  | App _ [x; y] ->
    if get_sort x = bool_sort && get_sort y = bool_sort && e = conjunction x y
    then And x y
    else if get_sort x = S.int_sort && get_sort y = S.int_sort then
      if e = compare true x y then Ge x y
      else if e = compare false x y then Le x y
      else if e = less x y then Lt x y else BooleanOther
    else BooleanOther
  | _ -> BooleanOther

let rec select (fuel:nat) (x:expr) (index:nat)
  : Tot (option expr) (decreases %[fuel; 0]) =
  if fuel = 0 || not (S.sequence_sort (get_sort x)) then None else
  let candidate = match G.evaluate 16 x with
  | Some xs -> if index < Q.len xs then Some (Q.nth xs index) else None
  | None ->
    (match H.conditional x with
     | Some (condition, a, b) ->
       (match select (fuel - 1) a index, select (fuel - 1) b index with
        | Some y, Some z -> Some (H.choose condition y z)
        | _ -> None)
     | _ ->
       (match S.view x with
        | S.Concat xs -> select_many (fuel - 1) xs index
        | _ -> None)) in
  match candidate with
  | Some out -> if get_sort out = S.element_sort (get_sort x) then Some out else None
  | _ -> None
and select_many (fuel:nat) (xs:list expr) (index:nat)
  : Tot (option expr) (decreases %[fuel; 1; xs]) =
  match xs with
  | [] -> None
  | x :: rest ->
    (match select fuel x index with
     | Some out -> Some out
     | None ->
       (match H.exact_length 16 x with
        | Some n -> if n <= index then select_many fuel rest (index - n) else None
        | _ -> None))

let suffix_length (a p n:expr) (k:int) =
  n = C.subtract (C.length a) p ||
  n = C.sum [C.numeral (-k); C.length a] ||
  n = C.sum [C.length a; C.numeral (-k)]

let suffix_access (x i:expr) : option expr =
  match S.view x with
  | S.Extract a p n ->
    (match S.number p with
     | Some k ->
       if k <= 0 || not (suffix_length a p n k) then None else
       let unknown = nth Uninterpreted x i in
       Some (H.choose (less i (C.numeral 0)) unknown
         (H.choose (compare true p (C.length a))
           (nth Uninterpreted (S.empty_expr (get_sort x)) i)
           (H.choose (less (C.sum [p; i]) (C.length a))
             (nth Interpreted a (C.sum [i; p])) unknown)))
     | _ -> None)
  | _ -> None

let rewrite_access (kind:accessor) (x i:expr) : option expr =
  if kind = Uninterpreted then
    (match H.conditional x with
     | Some (condition, a, b) ->
       Some (H.choose condition (nth Uninterpreted a i) (nth Uninterpreted b i))
     | _ -> None)
  else if kind = Public && H.exhausted 16 x i then Some (nth Uninterpreted x i)
  else
    let selected =
      match S.number i with Some n -> if n >= 0 then select 16 x n else None | _ -> None in
    match selected with
    | Some out -> Some out
    | None ->
      if kind = Public then
        (match suffix_access x i with
         | Some out -> Some out
         | _ -> Some (H.choose (guard x i) (nth Interpreted x i) (nth Uninterpreted x i)))
      else
        match S.view x with
        | S.At y j ->
          if S.number i = Some 0 && S.number j = Some 0
          then Some (nth Interpreted y i) else None
        | _ ->
          (match H.conditional x with
           | Some (condition, a, b) ->
             Some (H.choose condition (nth Interpreted a i) (nth Interpreted b i))
           | _ -> None)
let step (e:expr) : option expr =
  match view e with Some (kind, x, i) -> rewrite_access kind x i | _ -> None
let rec normalize (fuel:nat) (e:expr) : Tot expr (decreases fuel) =
  if fuel = 0 then e else
  match H.conditional e with
  | Some (condition, x, y) ->
    let a = normalize (fuel - 1) x in
    let b = normalize (fuel - 1) y in
    if a = b then a else H.choose condition a b
  | _ ->
    (match step e with Some out -> normalize (fuel - 1) out | _ -> e)
let check (x y:expr) =
  Some? (expression_budget 512 x) && Some? (expression_budget 512 y) &&
  D.scoped [] x && D.scoped [] y && get_sort x = get_sort y &&
  normalize 16 x = normalize 16 y

let lookup (#a:Type) (xs:Q.seq a) (index:int) : GTot (option a) =
  if index < 0 || index >= Q.len xs then None else Some (Q.nth xs index)
let inside (#a:Type) (unknown:sort -> Q.seq a -> int -> GTot a)
    (s:sort) (xs:Q.seq a) (index:int) : GTot a =
  match lookup xs index with Some value -> value | None -> unknown s xs index
let boolean_meaning (integer:expr -> GTot int) (boolean:expr -> GTot bool) (e:expr) : GTot bool =
  match boolean_view e with
  | Not x -> not (boolean x)
  | And x y -> boolean x && boolean y
  | Ge x y -> integer x >= integer y
  | Le x y -> integer x <= integer y
  | Lt x y -> integer x < integer y
  | BooleanOther -> boolean e
let access_value (#a:Type) (internal_unknown external_unknown:sort -> Q.seq a -> int -> GTot a)
    (kind:accessor) (s:sort) (xs:Q.seq a) (index:int) : GTot a =
  match kind with
  | Public ->
    if index < 0 || index >= Q.len xs then external_unknown s xs index
    else inside internal_unknown s xs index
  | Interpreted -> inside internal_unknown s xs index
  | Uninterpreted -> external_unknown s xs index
let element_meaning (#a:Type) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (internal_unknown external_unknown:sort -> Q.seq a -> int -> GTot a) (e:expr) : GTot a =
  match H.conditional e with
  | Some (condition, x, y) -> if boolean condition then element x else element y
  | _ ->
    (match view e with
     | Some (kind, x, i) ->
       access_value internal_unknown external_unknown kind (get_sort x) (v x) (integer i)
     | _ -> element e)
let model (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (internal_unknown external_unknown:sort -> Q.seq a -> int -> GTot a) : GTot prop =
  H.model v element integer boolean /\
  (forall e. boolean e == boolean_meaning integer boolean e) /\
  (forall e. element e == element_meaning v element integer boolean
                            internal_unknown external_unknown e)

val lemma_select (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (internal_unknown external_unknown:sort -> Q.seq a -> int -> GTot a)
    (fuel:nat) (x:expr) (index:nat) (out:expr)
  : Lemma (requires model v element integer boolean internal_unknown external_unknown /\
                     select fuel x index == Some out)
          (ensures lookup (v x) index == Some (element out) /\
                   get_sort out == S.element_sort (get_sort x))
val lemma_step (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (internal_unknown external_unknown:sort -> Q.seq a -> int -> GTot a) (e out:expr)
  : Lemma (requires model v element integer boolean internal_unknown external_unknown /\ step e == Some out)
          (ensures element e == element out /\ get_sort e == get_sort out)
val lemma_normalize (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (internal_unknown external_unknown:sort -> Q.seq a -> int -> GTot a) (fuel:nat) (e:expr)
  : Lemma (requires model v element integer boolean internal_unknown external_unknown)
          (ensures element e == element (normalize fuel e) /\
                   get_sort (normalize fuel e) == get_sort e)

let typed_element (#a:Type) (#base:sort -> Type0) (sigma:V.signature)
    (i:V.interpretation base sigma) (rho:V.environment base sigma [])
    (project:(s:sort -> V.value base sigma s -> GTot a))
    (unknown:sort -> Q.seq a -> int -> GTot a) (e:expr) : GTot a =
  if D.scoped [] e then project (get_sort e) (V.evaluate sigma i [] rho e)
  else unknown (get_sort e) [] 0
val lemma_check (#a:eqtype) (#base:sort -> Type0) (sigma:V.signature)
    (i:V.interpretation base sigma) (rho:V.environment base sigma [])
    (sequence:expr -> GTot (Q.seq a)) (element:expr -> GTot a)
    (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (element_project:(s:sort -> V.value base sigma s -> GTot a))
    (internal_unknown external_unknown:sort -> Q.seq a -> int -> GTot a)
    (x y:expr)
  : Lemma (requires check x y /\
      model sequence element integer boolean internal_unknown external_unknown /\
      (forall e. D.scoped [] e ==>
        element e == typed_element sigma i rho element_project internal_unknown e) /\
      (forall (s:sort) (u v:V.value base sigma s).
        s == get_sort x /\ element_project s u == element_project s v ==> u == v))
    (ensures V.evaluate sigma i [] rho x == V.evaluate sigma i [] rho y)
