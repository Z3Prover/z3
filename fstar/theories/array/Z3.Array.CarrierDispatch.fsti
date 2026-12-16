module Z3.Array.CarrierDispatch

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

open Z3.Ast.Syntax
module L = FStar.List.Tot
module A = Z3.Array.Syntax
module P = Z3.Array.PrimitiveDispatch
module F = Z3.Array.FunctionDispatch
module N = Z3.Arith.Linear.Syntax
module D = Z3.Ast.Scope

let array_sort (s:sort) = ArraySort [s] N.int_s

let array_index (s:sort) : option sort =
  match s with
  | ArraySort [BaseSort n] t -> if t = N.int_s then Some (BaseSort n) else None
  | _ -> None

let carrier (e:expr) : option sort =
  match array_index (get_sort e) with
  | Some s -> Some s
  | None ->
    (match e with
     | App _ [a; _] -> array_index (get_sort a)
     | Quantifier Forall_k [BaseSort n] r _ ->
       if r = bool_sort then Some (BaseSort n) else None
     | _ -> None)

type child (e:expr) = x:expr{x << e}

let select_parts (s:sort) (e:expr) : option (child e & child e) =
  match e with
  | App _ [a; k] ->
    if get_sort a = array_sort s && A.select_parts e = Some (a, k)
    then Some (a, k) else None
  | _ -> None

let store_parts (s:sort) (e:expr) : option (child e & child e & child e) =
  match e with
  | App _ [a; k; v] ->
    if get_sort a = array_sort s && A.store_parts e = Some (a, k, v)
    then Some (a, k, v) else None
  | _ -> None

let constant_parts (s:sort) (e:expr) : option (child e) =
  match e with
  | App f [v] ->
    if f.range = array_sort s && A.const_array f v then Some v else None
  | _ -> None

let closed_scalar (e:expr) : bool =
  F.closed_atom e ||
  (D.scoped [] e &&
   (match e with
    | App f xs -> Some? (F.function_id f) && sorts_match xs f.domain
    | _ -> false))

let conditional_parts (s:sort) (e:expr) : option (child e & child e & child e & child e) =
  match e with
  | App _ [c; t; u] ->
    (match c with
     | App _ [a; b] ->
       if get_sort e = N.int_s && A.ite_parts e = Some (c, t, u) &&
          get_sort a = s && A.equality_parts c = Some (a, b)
       then Some (a, b, t, u) else None
     | _ -> None)
  | _ -> None

type key =
  | Point : key
  | Bound : nat -> key
  | Atom : expr -> key

type normal =
  | Literal : int -> normal
  | Scalar : expr -> normal
  | IfEqual : key -> key -> normal -> normal -> normal

let normalize_index (s:sort) (e:expr) (env:list key) : option key =
  if get_sort e <> s then None
  else match e with
  | Var n _ -> F.lookup n env
  | _ -> if F.closed_atom e then Some (Atom e) else None

let rec normalize_number (s:sort) (e:expr) (env:list key)
  : Tot (option normal) (decreases e) =
  if get_sort e <> N.int_s then None
  else match P.literal e with
  | Some n -> Some (Literal n)
  | None ->
    (match select_parts s e, conditional_parts s e with
     | Some (a, k), _ ->
       (match normalize_index s k env with
        | Some q -> normalize_read s a env q
        | None -> None)
     | _, Some (k, j, a, b) ->
       (match normalize_index s k env, normalize_index s j env,
              normalize_number s a env, normalize_number s b env with
        | Some x, Some y, Some t, Some u -> Some (IfEqual x y t u)
        | _, _, _, _ -> None)
     | _, _ -> if closed_scalar e then Some (Scalar e) else None)

and normalize_read (s:sort) (e:expr) (env:list key) (q:key)
  : Tot (option normal) (decreases e) =
  if get_sort e <> array_sort s then None
  else match e with
  | Quantifier Lambda_k [t] r body ->
    if t = s && r = array_sort s then normalize_number s body (q :: env) else None
  | _ ->
    (match store_parts s e, constant_parts s e with
     | Some (a, k, v), _ ->
       (match normalize_index s k env, normalize_number s v env,
              normalize_read s a env q with
        | Some j, Some w, Some base -> Some (IfEqual q j w base)
        | _, _, _ -> None)
     | _, Some v -> normalize_number s v env
     | _, _ -> None)

let normalize_predicate (s:sort) (e:expr) (env:list key) : option (normal & normal) =
  match A.equality_parts e with
  | Some (a, b) ->
    if get_sort a = array_sort s then
      (match normalize_read s a env Point, normalize_read s b env Point with
       | Some x, Some y -> Some (x, y) | _, _ -> None)
    else if get_sort a = N.int_s then
      (match normalize_number s a env, normalize_number s b env with
       | Some x, Some y -> Some (x, y) | _, _ -> None)
    else None
  | None ->
    (match e with
     | Quantifier Forall_k [t] r body ->
       if t <> s || r <> bool_sort then None
       else (match F.int_equality body with
             | Some (a, b) ->
               (match normalize_number s a (Point :: env),
                      normalize_number s b (Point :: env) with
                | Some x, Some y -> Some (x, y) | _, _ -> None)
             | None -> None)
     | _ -> None)

let initial_env (scope:list sort) : list key =
  match scope with [] -> [] | _ -> [Bound 0]

let valid_scope (s:sort) (scope:list sort) : bool = scope = [] || scope = [s]

let check_at (s:sort) (scope:list sort) (a b:expr) : bool =
  valid_scope s scope && D.scoped scope a && D.scoped scope b && get_sort a = get_sort b &&
  (let env = initial_env scope in
   if get_sort a = N.int_s then
     (match normalize_number s a env, normalize_number s b env with
      | Some x, Some y -> x = y | _, _ -> false)
   else if get_sort a = array_sort s then
     (match normalize_read s a env Point, normalize_read s b env Point with
      | Some x, Some y -> x = y | _, _ -> false)
   else if get_sort a = bool_sort then
     (match normalize_predicate s a env, normalize_predicate s b env with
      | Some (x, y), Some (u, v) -> (x = u && y = v) || (x = v && y = u)
      | _, _ -> false)
   else false)

let selected_carrier (a b:expr) : option sort =
  match carrier a with Some s -> Some s | None -> carrier b

let check_in (scope:list sort) (a b:expr) : bool =
  Some? (arguments_budget 256 [a; b]) &&
  (match selected_carrier a b with Some s -> check_at s scope a b | None -> false)

let check (a b:expr) : bool = check_in [] a b

(* The index carrier is arbitrary and inhabited, not an integer encoding of U. *)
noeq type model (i:Type0) = {
  witness: i;
  indices: expr -> GTot i;
  integers: F.model;
  arrays: expr -> i -> GTot int;
  booleans: expr -> GTot bool;
}

val index (#i:Type0) (m:model i) (env:list i) (e:expr) : GTot i
val number (#i:Type0) (s:sort) (m:model i) (env:list i) (e:expr) : GTot int
val read (#i:Type0) (s:sort) (m:model i) (env:list i) (e:expr) (q:i) : GTot int
val truth (#i:Type0) (s:sort) (m:model i) (env:list i) (e:expr) : GTot bool

let equivalent (#i:Type0) (s:sort) (m:model i) (env:list i) (a b:expr) : prop =
  get_sort a == get_sort b /\
  (if get_sort a = N.int_s then number s m env a == number s m env b
   else if get_sort a = array_sort s then
     (forall (q:i). read s m env a q == read s m env b q)
   else if get_sort a = bool_sort then truth s m env a == truth s m env b
   else False)

val lemma_check_at (#i:Type0) (s:sort) (m:model i) (scope:list sort)
                   (env:list i) (a b:expr)
  : Lemma (requires check_at s scope a b /\ L.length env == L.length scope)
          (ensures D.scoped scope a /\ D.scoped scope b /\ equivalent s m env a b)

val lemma_check_in (#i:Type0) (s:sort) (m:model i) (scope:list sort)
                   (env:list i) (a b:expr)
  : Lemma (requires check_in scope a b /\ selected_carrier a b == Some s /\
                    L.length env == L.length scope)
          (ensures D.scoped scope a /\ D.scoped scope b /\ equivalent s m env a b)

val lemma_singleton_store (s:sort) (m:model unit) (env:list unit) (e:expr) (a k v:child e)
  : Lemma (requires store_parts s e == Some (a, k, v))
          (ensures forall (q:unit). read s m env e q == number s m env v)
