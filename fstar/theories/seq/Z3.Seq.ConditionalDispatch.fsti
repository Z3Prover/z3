module Z3.Seq.ConditionalDispatch

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

open Z3.Ast.Syntax
open Z3.Ast.Tags
module S = Z3.Seq.RewriteDispatch
module C = Z3.Seq.ScalarDispatch
module G = Z3.Seq.GroundDispatch
module Q = Z3.Seq.Semantics
module D = Z3.Ast.Scope
module V = Z3.Datatype.Value
module L = FStar.List.Tot

let choose (condition x y:expr) =
  let s = get_sort x in
  App (S.decl op_ite "if" [bool_sort; s; s] s) [condition; x; y]
let conditional (e:expr) : option (expr & expr & expr) =
  match e with
  | App _ [condition; x; y] ->
    if get_sort condition = bool_sort && get_sort x = get_sort y &&
       e = choose condition x y then Some (condition, x, y) else None
  | _ -> None

let rec exact_length (fuel:nat) (e:expr) : Tot (option nat) (decreases fuel) =
  if fuel = 0 || not (S.sequence_sort (get_sort e)) then None else
  match G.evaluate 16 e with
  | Some xs -> Some (Q.len xs)
  | None ->
    (match conditional e with
     | Some (_, x, y) ->
       (match exact_length (fuel - 1) x, exact_length (fuel - 1) y with
        | Some n, Some m -> if n = m then Some n else None
        | _ -> None)
     | _ -> None)

let exhausted (fuel:nat) (x i:expr) =
  match S.number i with
  | Some n ->
    n < 0 ||
    (match exact_length fuel x with Some k -> k <= n | _ -> false)
  | _ -> false
let rec constant (fuel:nat) (e:expr)
  : Tot (option (list expr)) (decreases fuel) =
  if fuel = 0 || not (S.sequence_sort (get_sort e)) then None else
  match G.evaluate 16 e with
  | Some xs -> Some xs
  | None ->
    (match conditional e with
     | Some (_, x, y) ->
       (match constant (fuel - 1) x, constant (fuel - 1) y with
        | Some xs, Some ys -> if xs = ys then Some xs else None
        | _ -> None)
     | _ ->
       (match S.view e with
        | S.Extract x i _ | S.At x i ->
          if exhausted (fuel - 1) x i then Some [] else None
        | _ -> None))

let integer_value (e:expr) : option int =
  match S.number e with
  | Some n -> Some n
  | None ->
    (match C.integer_view e with
     | C.Length x ->
       (match exact_length 16 x with Some n -> Some n | _ -> None)
     | _ -> None)
let hoist_concat (e:expr) : option expr =
  match S.view e with
  | S.At head index ->
    (match conditional head with
     | Some (condition, x, y) ->
       let s = get_sort e in
       Some (choose condition (S.at_expr s x index) (S.at_expr s y index))
     | _ -> None)
  | S.Concat [head; tail] ->
    (match conditional head with
     | Some (condition, x, y) ->
       let s = get_sort e in
       Some (choose condition (S.concat_expr s [x; tail]) (S.concat_expr s [y; tail]))
     | _ -> None)
  | _ -> None
let check (x y:expr) =
  Some? (expression_budget 512 x) && Some? (expression_budget 512 y) &&
  D.scoped [] x && D.scoped [] y && get_sort x = get_sort y &&
  (if S.sequence_sort (get_sort x) then
     (Some? (constant 16 x) && constant 16 x = constant 16 y) ||
     hoist_concat x = Some y || hoist_concat y = Some x
   else get_sort x = S.int_sort &&
        Some? (integer_value x) && integer_value x = integer_value y)

let sequence_meaning (#a:Type) (v:expr -> GTot (Q.seq a))
    (boolean:expr -> GTot bool) (e:expr) : GTot (Q.seq a) =
  if S.sequence_sort (get_sort e) then
    match conditional e with
    | Some (condition, x, y) -> if boolean condition then v x else v y
    | _ -> v e
  else v e
let model (#a:eqtype) (v:expr -> GTot (Q.seq a)) (element:expr -> GTot a)
    (integer:expr -> GTot int) (boolean:expr -> GTot bool) : GTot prop =
  G.model v element integer boolean /\
  (forall e. v e == sequence_meaning v boolean e)

val lemma_conditional (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (e condition x y:expr)
  : Lemma (requires model v element integer boolean /\ S.sequence_sort (get_sort e) /\
                     conditional e == Some (condition, x, y))
          (ensures v e == (if boolean condition then v x else v y))
val lemma_exact_length (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (fuel:nat) (e:expr) (n:nat)
  : Lemma (requires model v element integer boolean /\ exact_length fuel e == Some n)
          (ensures Q.len (v e) == n)
val lemma_exhausted (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (fuel:nat) (x i:expr)
  : Lemma (requires model v element integer boolean /\ exhausted fuel x i)
          (ensures integer i < 0 \/ Q.len (v x) <= integer i)
val lemma_constant (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (fuel:nat) (e:expr) (xs:list expr)
  : Lemma (requires model v element integer boolean /\ constant fuel e == Some xs)
          (ensures v e == G.denote element xs)
val lemma_check_values (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (x y:expr)
  : Lemma (requires model v element integer boolean /\ check x y)
          (ensures (S.sequence_sort (get_sort x) ==> v x == v y) /\
                   (get_sort x == S.int_sort ==> integer x == integer y))

val lemma_check (#a:eqtype) (#base:sort -> Type0) (sigma:V.signature)
    (i:V.interpretation base sigma) (rho:V.environment base sigma [])
    (sequence:expr -> GTot (Q.seq a)) (integer:expr -> GTot int)
    (sequence_project:(s:sort -> V.value base sigma s -> GTot (Q.seq a)))
    (integer_project:(s:sort -> V.value base sigma s -> GTot int))
    (element:expr -> GTot a) (boolean:expr -> GTot bool) (x y:expr)
  : Lemma (requires check x y /\
      model sequence element integer boolean /\
      (forall e. D.scoped [] e /\ S.sequence_sort (get_sort e) ==>
        sequence e == S.typed_sequence sigma i rho sequence_project e) /\
      (forall e. D.scoped [] e /\ get_sort e == S.int_sort ==>
        integer e == C.typed_integer sigma i rho integer_project e) /\
      (forall (s:sort) (u v:V.value base sigma s).
        s == get_sort x /\ S.sequence_sort s /\
        sequence_project s u == sequence_project s v ==> u == v) /\
      (forall (s:sort) (u v:V.value base sigma s).
        s == S.int_sort /\ integer_project s u == integer_project s v ==> u == v))
    (ensures V.evaluate sigma i [] rho x == V.evaluate sigma i [] rho y)
