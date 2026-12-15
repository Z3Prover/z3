module Z3.Array.BooleanDispatch

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

open Z3.Ast.Syntax
module L = FStar.List.Tot
module T = Z3.Bool.TruthTable
module B = Z3.Bool.Syntax
module A = Z3.Array.Syntax
module D = Z3.Ast.Scope
module ID = FStar.IndefiniteDescription

let bool_array = ArraySort [SortApp IntSymbol []] bool_sort
type operation = | MapNot | MapAnd | MapOr | Union | Difference | Subset
let rec array_domains (ss:list sort) : Tot bool (decreases ss) =
  match ss with [] -> true | s :: rest -> s = bool_array && array_domains rest
let operation_of (f:func_decl) (args:list expr) : option operation =
  if f.int_params <> [] || not (sorts_match args f.domain) ||
     not (array_domains f.domain) then None
  else if f.interp = Some 705 && f.decl_name = "array.set.subset" &&
          f.domain = [bool_array; bool_array] && f.range = bool_sort then Some Subset
  else if f.range <> bool_array then None
  else if f.interp = Some 700 && f.decl_name = "array.map.not" &&
          f.domain = [bool_array] then Some MapNot
  else if f.interp = Some 704 && f.decl_name = "array.set.difference" &&
          f.domain = [bool_array; bool_array] then Some Difference
  else if L.length args > 4 then None
  else if f.interp = Some 703 && f.decl_name = "array.set.union" &&
          L.length args > 0 then Some Union
  else if L.length args < 2 then None
  else if f.interp = Some 701 && f.decl_name = "array.map.and" then Some MapAnd
  else if f.interp = Some 702 && f.decl_name = "array.map.or" then Some MapOr
  else None

let constant (f:func_decl) (args:list expr) : option bool =
  match args with
  | [App g []] ->
    if f.interp = Some Z3.Ast.Tags.op_const_array && f.decl_name = "const" &&
       f.domain = [bool_sort] && f.range = bool_array && f.int_params = [] then
      (match B.native_bool_op g [] with T.BTrue -> Some true | T.BFalse -> Some false | _ -> None)
    else None
  | _ -> None

let rec compile (e:expr) : Tot (T.formula expr) (decreases e) =
  match e with
  | App f args ->
    (match operation_of f args, args with
     | Some MapNot, [a] -> T.Not (compile a)
     | Some MapAnd, _ -> T.Nary T.And (compile_args args)
     | Some MapOr, _ -> T.Nary T.Or (compile_args args)
     | Some Union, _ -> T.Nary T.Or (compile_args args)
     | Some Difference, [a; b] -> T.Nary T.And [compile a; T.Not (compile b)]
     | _, _ -> (match constant f args with Some b -> T.Bool b | None -> T.Atom e))
  | _ -> T.Atom e
and compile_args (es:list expr) : Tot (list (T.formula expr)) (decreases es) =
  match es with [] -> [] | e :: rest -> compile e :: compile_args rest

let predicate (e:expr) : option (T.formula expr) =
  match e with
  | App f [a; b] ->
    if operation_of f [a; b] = Some Subset
    then Some (T.Implies (compile a) (compile b))
    else if A.equality_parts e = Some (a, b) && get_sort a = bool_array
    then Some (T.Eq (compile a) (compile b))
    else None
  | _ -> None

let check_trees (a b:T.formula expr) : bool =
  let atoms = T.unique (L.append (T.support a) (T.support b)) in
  L.length atoms <= 3 && T.check_rows atoms (fun _ -> false) a b
let check (a b:expr) : bool =
  D.scoped [] a && D.scoped [] b && Some? (arguments_budget 128 [a; b]) &&
  (if get_sort a = bool_array && get_sort b = bool_array then check_trees (compile a) (compile b)
   else if get_sort a = bool_sort && get_sort b = bool_sort then
     (match predicate a, predicate b with Some x, Some y -> check_trees x y | _, _ -> false)
   else false)

noeq type model = {
  arrays:expr -> int -> GTot bool;
  booleans:expr -> GTot bool;
}
let read (m:model) (a:expr) (k:int) : GTot bool =
  T.geval (fun atom -> m.arrays atom k) (compile a)
let truth (m:model) (e:expr) : GTot bool =
  match predicate e with
  | Some f -> ID.strong_excluded_middle (forall (k:int). T.geval (fun a -> m.arrays a k) f)
  | None -> m.booleans e
let equivalent (m:model) (a b:expr) : prop =
  (get_sort a == bool_array /\ get_sort b == bool_array /\
   (forall (k:int). read m a k == read m b k)) \/
  (get_sort a == bool_sort /\ get_sort b == bool_sort /\ truth m a == truth m b)

val lemma_check (m:model) (a b:expr)
  : Lemma (requires check a b)
          (ensures D.scoped [] a /\ D.scoped [] b /\ equivalent m a b)
