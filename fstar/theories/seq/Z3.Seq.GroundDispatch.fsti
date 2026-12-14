module Z3.Seq.GroundDispatch

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

open Z3.Ast.Syntax
module S = Z3.Seq.RewriteDispatch
module C = Z3.Seq.ScalarDispatch
module Q = Z3.Seq.Semantics
module D = Z3.Ast.Scope
module V = Z3.Datatype.Value
module L = FStar.List.Tot

let op_string_literal = 422
let op_character = 423
let char_sort = SortApp CharSymbol []
let string_sort = SortApp SeqSymbol [char_sort]
let valid_character (n:int) = 0 <= n && n <= 196607
let character (n:int) =
  App { (S.decl op_character "Char" [] char_sort) with int_params = [n] } []
let literal (e:expr) : option (list expr) =
  match e with
  | App f [] ->
    if f = { (S.decl op_string_literal "String" [] string_sort) with int_params = f.int_params } &&
       L.length f.int_params <= 512 && L.for_all valid_character f.int_params
    then Some (L.map character f.int_params) else None
  | _ -> None

let rec evaluate (fuel:nat) (e:expr) : Tot (option (list expr)) (decreases %[fuel; 0]) =
  if fuel = 0 then None else
  match literal e with
  | Some xs -> Some xs
  | None ->
    (match S.view e with
     | S.Empty -> Some []
     | S.Unit x -> Some [x]
     | S.Concat xs -> evaluate_many (fuel - 1) xs
     | S.Extract x i n ->
       (match evaluate (fuel - 1) x, S.number i, S.number n with
        | Some xs, Some p, Some k -> Some (Q.extract xs p k)
        | _ -> None)
     | S.At x i ->
       (match evaluate (fuel - 1) x, S.number i with
        | Some xs, Some p -> Some (Q.at xs p)
        | _ -> None)
     | S.Power x n ->
       (match evaluate (fuel - 1) x, S.number n with
        | Some xs, Some k ->
          if k <= 0 || xs = [] then Some []
          else if k <= 512 && Q.len xs * k <= 512 then Some (Q.power xs k) else None
        | _ -> None)
     | _ -> None)
and evaluate_many (fuel:nat) (xs:list expr)
  : Tot (option (list expr)) (decreases %[fuel; 1; xs]) =
  match xs with
  | [] -> Some []
  | x :: rest ->
    (match evaluate fuel x, evaluate_many fuel rest with
     | Some ys, Some zs ->
       if Q.len ys + Q.len zs <= 512 then Some (Q.concat ys zs) else None
     | _ -> None)

let integer_value (e:expr) : option int =
  match S.number e with
  | Some n -> Some n
  | None ->
    (match C.integer_view e with
     | C.Length x -> (match evaluate 16 x with Some xs -> Some (Q.len xs) | _ -> None)
     | _ -> None)
let check (x y:expr) =
  Some? (expression_budget 512 x) && Some? (expression_budget 512 y) &&
  D.scoped [] x && D.scoped [] y && get_sort x = get_sort y &&
  (if S.sequence_sort (get_sort x) then
     Some? (evaluate 16 x) && evaluate 16 x = evaluate 16 y
   else get_sort x = S.int_sort && Some? (integer_value x) && integer_value x = integer_value y)

let rec denote (#a:Type) (element:expr -> GTot a) (xs:list expr) : GTot (Q.seq a) =
  match xs with [] -> [] | x :: rest -> element x :: denote element rest
let model (#a:eqtype) (v:expr -> GTot (Q.seq a)) (element:expr -> GTot a)
    (integer:expr -> GTot int) (boolean:expr -> GTot bool) : GTot prop =
  C.model v element integer boolean /\
  (forall e xs. literal e == Some xs ==> v e == denote element xs)

val lemma_evaluate (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (fuel:nat) (e:expr) (xs:list expr)
  : Lemma (requires model v element integer boolean /\ evaluate fuel e == Some xs)
          (ensures v e == denote element xs)
val lemma_check_values (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (x y:expr)
  : Lemma (requires model v element integer boolean /\ check x y)
          (ensures (S.sequence_sort (get_sort x) ==> v x == v y) /\
                   (get_sort x == S.int_sort ==> integer x == integer y))

val lemma_check (#a:eqtype) (#base:sort -> Type0) (sigma:V.signature)
    (i:V.interpretation base sigma) (rho:V.environment base sigma [])
    (sequence_project:(s:sort -> V.value base sigma s -> GTot (Q.seq a)))
    (integer_project:(s:sort -> V.value base sigma s -> GTot int))
    (element:expr -> GTot a) (boolean:expr -> GTot bool) (x y:expr)
  : Lemma (requires check x y /\
      model (S.typed_sequence sigma i rho sequence_project) element
            (C.typed_integer sigma i rho integer_project) boolean /\
      (forall (s:sort) (u v:V.value base sigma s).
        S.sequence_sort s /\ sequence_project s u == sequence_project s v ==> u == v) /\
      (forall (s:sort) (u v:V.value base sigma s).
        s == S.int_sort /\ integer_project s u == integer_project s v ==> u == v))
    (ensures V.evaluate sigma i [] rho x == V.evaluate sigma i [] rho y)
