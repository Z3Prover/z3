module Z3.Array.FunctionDispatch

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

open Z3.Ast.Syntax
module L = FStar.List.Tot
module A = Z3.Array.Syntax
module P = Z3.Array.PrimitiveDispatch
module N = Z3.Arith.Linear.Syntax
module D = Z3.Ast.Scope

let int_array = P.int_array

let identity (f:func_decl) (name:string) (tag:int) : option int =
  if f.decl_name <> name || f.interp <> Some tag then None
  else match f.int_params with [i] -> if i >= 0 then Some i else None | _ -> None

let function_id (f:func_decl) : option int =
  if f.range <> N.int_s ||
     (f.domain <> [N.int_s] && f.domain <> [N.int_s; N.int_s]) then None
  else identity f "int.function" 708

let map_id (f:func_decl) : option int =
  if f.range <> int_array ||
     (f.domain <> [int_array] && f.domain <> [int_array; int_array]) then None
  else identity f "array.map.function" 706

let as_array_id (f:func_decl) : option int =
  if f.range <> int_array || f.domain <> [] then None
  else identity f "array.as-function" 707

let closed_atom (e:expr) : bool =
  D.scoped [] e &&
  (match e with App f xs -> f.interp = None && f.int_params = [] &&
                           sorts_match xs f.domain | _ -> false)

type child (e:expr) = x:expr{x << e}

let select_parts (e:expr) : option (child e & child e) =
  match e with
  | App _ [a; k] -> if P.select_parts e = Some (a, k) then Some (a, k) else None
  | _ -> None

let store_parts (e:expr) : option (child e & child e & child e) =
  match e with
  | App _ [a; k; v] -> if P.store_parts e = Some (a, k, v) then Some (a, k, v) else None
  | _ -> None

let constant_parts (e:expr) : option (child e) =
  match e with
  | App _ [v] -> if P.constant_parts e = Some v then Some v else None
  | _ -> None

let plus_parts (e:expr) : option (child e & child e) =
  match e with
  | App f [a; b] ->
    if f.range = N.int_s && N.operation_of f [a; b] = Some N.Add
    then Some (a, b) else None
  | _ -> None

let int_equality (e:expr) : option (child e & child e) =
  match e with
  | App _ [a; b] ->
    if A.equality_parts e = Some (a, b) && get_sort a = N.int_s
    then Some (a, b) else None
  | _ -> None

let conditional_parts (e:expr) : option (child e & child e & child e & child e) =
  match e with
  | App _ [c; t; u] ->
    (match c with
     | App _ [a; b] ->
       if A.ite_parts e = Some (c, t, u) && int_equality c = Some (a, b)
       then Some (a, b, t, u) else None
     | _ -> None)
  | _ -> None

type normal =
  | Literal : int -> normal
  | Index : normal
  | Scalar : expr -> normal
  | Read : expr -> normal -> normal
  | Apply : int -> list normal -> normal
  | Plus : normal -> normal -> normal
  | IfEqual : normal -> normal -> normal -> normal -> normal

let rec distribute (fuel:nat) (i:int) (ns:list normal)
  : Tot (option normal) (decreases fuel) =
  match ns with
  | [IfEqual a b t u] ->
    if fuel = 0 then None
    else (match distribute ((fuel - 1) / 2) i [t],
                distribute ((fuel - 1) / 2) i [u] with
          | Some x, Some y -> Some (IfEqual a b x y) | _, _ -> None)
  | [IfEqual a b t u; v] ->
    if fuel = 0 then None
    else (match distribute ((fuel - 1) / 2) i [t; v],
                distribute ((fuel - 1) / 2) i [u; v] with
          | Some x, Some y -> Some (IfEqual a b x y) | _, _ -> None)
  | [v; IfEqual a b t u] ->
    if fuel = 0 then None
    else (match distribute ((fuel - 1) / 2) i [v; t],
                distribute ((fuel - 1) / 2) i [v; u] with
          | Some x, Some y -> Some (IfEqual a b x y) | _, _ -> None)
  | _ -> Some (Apply i ns)

let rec lookup (#a:Type) (n:nat) (xs:list a) : Tot (option a) (decreases xs) =
  match xs with [] -> None | x :: rest -> if n = 0 then Some x else lookup (n - 1) rest

let rec normalize_number (e:expr) (env:list normal)
  : Tot (option normal) (decreases e) =
  if get_sort e <> N.int_s then None
  else match P.literal e with
  | Some n -> Some (Literal n)
  | None ->
    (match e with
     | Var n _ -> lookup n env
     | App f xs ->
       (match function_id f with
        | Some i ->
          if not (sorts_match xs f.domain) then None
          else (match normalize_numbers xs env with
                | Some ns -> distribute 128 i ns | None -> None)
        | None ->
          (match select_parts e, plus_parts e, conditional_parts e with
           | Some (a, k), _, _ ->
             (match normalize_number k env with
              | Some q -> normalize_read a env q | None -> None)
           | _, Some (a, b), _ ->
             (match normalize_number a env, normalize_number b env with
              | Some x, Some y -> Some (Plus x y) | _, _ -> None)
           | _, _, Some (k, j, a, b) ->
             (match normalize_number k env, normalize_number j env,
                    normalize_number a env, normalize_number b env with
              | Some x, Some y, Some t, Some u -> Some (IfEqual x y t u)
              | _, _, _, _ -> None)
           | _, _, _ -> if closed_atom e then Some (Scalar e) else None))
     | _ -> None)

and normalize_read (e:expr) (env:list normal) (q:normal)
  : Tot (option normal) (decreases e) =
  if get_sort e <> int_array then None
  else match e with
  | Quantifier Lambda_k [s] r body ->
    if s = N.int_s && r = int_array then normalize_number body (q :: env) else None
  | App f xs ->
    if not (sorts_match xs f.domain) then None
    else (match map_id f, as_array_id f, store_parts e, constant_parts e with
          | Some i, _, _, _ ->
            (match normalize_reads xs env q with
             | Some ns -> distribute 128 i ns | None -> None)
          | _, Some i, _, _ -> distribute 128 i [q]
          | _, _, Some (a, k, v), _ ->
            (match normalize_number k env, normalize_number v env,
                   normalize_read a env q with
             | Some j, Some w, Some base -> Some (IfEqual q j w base)
             | _, _, _ -> None)
          | _, _, _, Some v -> normalize_number v env
          | _, _, _, _ -> if closed_atom e then Some (Read e q) else None)
  | _ -> None

and normalize_numbers (es:list expr) (env:list normal)
  : Tot (option (list normal)) (decreases es) =
  match es with
  | [] -> Some []
  | e :: rest ->
    (match normalize_number e env, normalize_numbers rest env with
     | Some n, Some ns -> Some (n :: ns) | _, _ -> None)

and normalize_reads (es:list expr) (env:list normal) (q:normal)
  : Tot (option (list normal)) (decreases es) =
  match es with
  | [] -> Some []
  | e :: rest ->
    (match normalize_read e env q, normalize_reads rest env q with
     | Some n, Some ns -> Some (n :: ns) | _, _ -> None)

let normalize_predicate (e:expr) : option (normal & normal) =
  match A.equality_parts e with
  | Some (a, b) ->
    if get_sort a = int_array then
      (match normalize_read a [] Index, normalize_read b [] Index with
       | Some x, Some y -> Some (x, y) | _, _ -> None)
    else if get_sort a = N.int_s then
      (match normalize_number a [], normalize_number b [] with
       | Some x, Some y -> Some (x, y) | _, _ -> None)
    else None
  | None ->
    (match e with
     | Quantifier Forall_k [s] r body ->
       if s <> N.int_s || r <> bool_sort then None
       else (match int_equality body with
             | Some (a, b) ->
               (match normalize_number a [Index], normalize_number b [Index] with
                | Some x, Some y -> Some (x, y) | _, _ -> None)
             | None -> None)
     | _ -> None)

let children (n:normal) : list normal =
  match n with
  | Read _ q -> [q]
  | Apply _ ns -> ns
  | Plus a b -> [a; b]
  | IfEqual a b c d -> [a; b; c; d]
  | _ -> []

let rec normal_budget (fuel:nat) (todo:list normal)
  : Tot (option nat) (decreases fuel) =
  match todo with
  | [] -> Some fuel
  | n :: rest -> if fuel = 0 then None
                else normal_budget (fuel - 1) (L.append (children n) rest)

let same_normal (a b:option normal) : bool =
  match a, b with
  | Some x, Some y -> Some? (normal_budget 512 [x; y]) && x = y
  | _, _ -> false

let same_predicate (a b:option (normal & normal)) : bool =
  match a, b with
  | Some (x, y), Some (u, v) ->
    Some? (normal_budget 512 [x; y; u; v]) &&
    ((x = u && y = v) || (x = v && y = u))
  | _, _ -> false

let check (a b:expr) : bool =
  Some? (arguments_budget 256 [a; b]) &&
  D.scoped [] a && D.scoped [] b && get_sort a = get_sort b &&
  (if get_sort a = N.int_s then same_normal (normalize_number a []) (normalize_number b [])
   else if get_sort a = int_array then same_normal (normalize_read a [] Index) (normalize_read b [] Index)
   else if get_sort a = bool_sort then same_predicate (normalize_predicate a) (normalize_predicate b)
   else false)

noeq type model = {
  scalars: expr -> GTot int;
  arrays: expr -> int -> GTot int;
  functions: int -> list int -> GTot int;
  booleans: expr -> GTot bool;
}

val number (m:model) (env:list int) (e:expr) : GTot int
val read (m:model) (env:list int) (e:expr) (q:int) : GTot int
val truth (m:model) (e:expr) : GTot bool
val evaluate (m:model) (q:int) (n:normal) : GTot int
val evaluate_args (m:model) (q:int) (ns:list normal) : GTot (list int)

let equivalent (m:model) (a b:expr) : prop =
  get_sort a == get_sort b /\
  (if get_sort a = N.int_s then number m [] a == number m [] b
   else if get_sort a = int_array then
     (forall (q:int). read m [] a q == read m [] b q)
   else if get_sort a = bool_sort then truth m a == truth m b
   else False)

val lemma_check (m:model) (a b:expr)
  : Lemma (requires check a b)
          (ensures D.scoped [] a /\ D.scoped [] b /\ equivalent m a b)
