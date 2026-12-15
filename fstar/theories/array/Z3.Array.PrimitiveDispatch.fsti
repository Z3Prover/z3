module Z3.Array.PrimitiveDispatch

#set-options "--fuel 2 --ifuel 0 --z3rlimit 10"

open Z3.Ast.Syntax
module A = Z3.Array.Syntax
module N = Z3.Arith.Linear.Syntax
module C = Z3.Proof.Clause
module D = Z3.Ast.Scope

let int_array : sort = ArraySort [N.int_s] N.int_s

let select_parts (e:expr) : option (expr & expr) =
  match A.select_parts e with
  | Some (a, k) -> if get_sort a = int_array then Some (a, k) else None
  | None -> None

let store_parts (e:expr) : option (expr & expr & expr) =
  match A.store_parts e with
  | Some (a, k, v) -> if get_sort a = int_array then Some (a, k, v) else None
  | None -> None

let constant_parts (e:expr) : option expr =
  match e with
  | App f [v] -> if f.range = int_array && A.const_array f v then Some v else None
  | _ -> None

let literal (e:expr) : option int =
  if get_sort e <> N.int_s then None
  else match N.numeral e with Some (n, 1) -> Some n | _ -> None

let different (a b:expr) : bool =
  match literal a, literal b with Some x, Some y -> x <> y | _, _ -> false

let select (a k:expr) : expr =
  App (Z3.Array.Soundness.select_decl N.int_s N.int_s) [a; k]

let store (a k v:expr) : expr =
  App (Z3.Array.Soundness.store_decl N.int_s N.int_s) [a; k; v]

let read_contract (e:expr) : option expr =
  match select_parts e with
  | Some (a, k) ->
    (match store_parts a with
     | Some (base, j, v) ->
       if j = k then Some v else if different j k then Some (select base k) else None
     | None -> constant_parts a)
  | None -> None

let rec erase (fuel:nat) (a k:expr) : Tot (option expr) (decreases fuel) =
  if fuel = 0 then None
  else match store_parts a with
  | Some (base, j, v) ->
    if j = k then Some base
    else (match erase (fuel - 1) base k with
          | Some b -> Some (store b j v)
          | None -> None)
  | None -> None

let store_contract (e:expr) : option expr =
  match store_parts e with
  | Some (a, k, v) ->
    if select_parts v = Some (a, k) || constant_parts a = Some v then Some a
    else (match erase 64 a k with Some base -> Some (store base k v) | None -> None)
  | None -> None

let expanded (s t:expr) : bool =
  match select_parts s, A.ite_parts t with
  | Some (a, k), Some (c, x, y) ->
    (match store_parts a, A.equality_parts c with
     | Some (base, j, v), Some (u, w) ->
       A.same_indices j k u w && x = v && select_parts y = Some (base, k)
     | _, _ -> false)
  | _, _ -> false

let swapped (s t:expr) : bool =
  match store_parts s, store_parts t with
  | Some (a, k, v), Some (b, j, w) ->
    (match store_parts a, store_parts b with
     | Some (base, j', w'), Some (base', k', v') ->
       base = base' && j = j' && k = k' && v = v' && w = w' && different j k
     | _, _ -> false)
  | _, _ -> false

let value_equality (t x y:expr) : bool =
  get_sort x = N.int_s && get_sort y = N.int_s &&
  (match A.equality_parts t with Some (u, v) -> A.same_indices x y u v | None -> false)

let conjunction_parts (e:expr) : option (expr & expr) =
  match e with
  | App f [a; b] ->
    if f = C.and_decl [a; b] && get_sort a = bool_sort && get_sort b = bool_sort
    then Some (a, b) else None
  | _ -> None

let read_equality (e a b k:expr) : bool =
  match A.equality_parts e with
  | Some (x, y) ->
    (select_parts x = Some (a, k) && select_parts y = Some (b, k)) ||
    (select_parts y = Some (a, k) && select_parts x = Some (b, k))
  | None -> false

let stored_equality (a b t:expr) : bool =
  match store_parts a with
  | Some (base, k, v) ->
    base = b &&
    (match A.equality_parts t with
     | Some (x, y) ->
       (select_parts x = Some (base, k) && y = v) ||
       (select_parts y = Some (base, k) && x = v)
     | None -> false)
  | None -> false

let equal_stores (a b t:expr) : bool =
  match store_parts a, store_parts b with
  | Some (base, k, v), Some (other, j, w) ->
    base = other && k = j && value_equality t v w
  | _, _ -> false

let expanded_equal_stores (a b t:expr) : bool =
  match store_parts a, store_parts b, conjunction_parts t with
  | Some (base, k, _), Some (other, j, _), Some (x, y) ->
    base = other && k = j && read_equality x a b k && read_equality y a b k
  | _, _, _ -> false

let constant_store_equality (a b t:expr) : bool =
  match store_parts a, constant_parts b, conjunction_parts t with
  | Some (base, _, v), Some w, Some (x, y) ->
    (match constant_parts base with
     | Some z ->
       (value_equality x w v && value_equality y w z) ||
       (value_equality y w v && value_equality x w z)
     | None -> false)
  | _, _, _ -> false

let equality_contract (s t:expr) : bool =
  match A.equality_parts s with
  | Some (a, b) ->
    (match constant_parts a, constant_parts b with
     | Some x, Some y -> value_equality t x y
     | _, _ -> false) ||
    stored_equality a b t || stored_equality b a t ||
    equal_stores a b t || expanded_equal_stores a b t ||
    constant_store_equality a b t || constant_store_equality b a t
  | None -> false

let directed (s t:expr) : bool =
  read_contract s = Some t || store_contract s = Some t ||
  expanded s t || swapped s t || equality_contract s t

let check (s t:expr) : bool =
  Some? (arguments_budget 512 [s; t]) &&
  D.scoped [] s && D.scoped [] t && get_sort s = get_sort t &&
  (directed s t || directed t s)

(* Opaque terms are arbitrary; only primitive Int-array operations are interpreted. *)
noeq type interpretation = {
  scalar: expr -> GTot int;
  array: expr -> int -> GTot int;
  boolean: expr -> GTot bool;
}

val number (m:interpretation) (e:expr) : GTot int
val read (m:interpretation) (a:expr) (k:int) : GTot int
val truth (m:interpretation) (e:expr) : GTot bool

let same_array (m:interpretation) (a b:expr) : prop =
  forall (k:int). read m a k == read m b k

let equivalent (m:interpretation) (a b:expr) : prop =
  get_sort a == get_sort b /\
  (if get_sort a = N.int_s then number m a == number m b
   else if get_sort a = int_array then same_array m a b
   else if get_sort a = bool_sort then truth m a == truth m b
   else False)

val lemma_literal (m:interpretation) (e:expr) (n:int)
  : Lemma (requires literal e == Some n) (ensures number m e == n)

val lemma_select (m:interpretation) (e a k:expr)
  : Lemma (requires select_parts e == Some (a, k))
          (ensures get_sort e == N.int_s /\ number m e == read m a (number m k))

val lemma_store (m:interpretation) (e a k v:expr) (q:int)
  : Lemma (requires store_parts e == Some (a, k, v))
          (ensures get_sort e == int_array /\
                   read m e q == (if number m k = q then number m v else read m a q))

val lemma_constant (m:interpretation) (e v:expr) (q:int)
  : Lemma (requires constant_parts e == Some v)
          (ensures get_sort e == int_array /\ get_sort v == N.int_s /\
                   read m e q == number m v)

val lemma_ite (m:interpretation) (e c t u:expr)
  : Lemma (requires A.ite_parts e == Some (c, t, u) /\ get_sort t == N.int_s)
          (ensures get_sort e == N.int_s /\
                   number m e == (if truth m c then number m t else number m u))

val lemma_equality (m:interpretation) (e a b:expr)
  : Lemma (requires A.equality_parts e == Some (a, b))
          (ensures get_sort e == bool_sort /\
                   (get_sort a = N.int_s ==> (truth m e <==> number m a == number m b)) /\
                   (get_sort a = int_array ==> (truth m e <==> same_array m a b)))

val lemma_conjunction (m:interpretation) (e a b:expr)
  : Lemma (requires conjunction_parts e == Some (a, b))
          (ensures get_sort e == bool_sort /\ truth m e == (truth m a && truth m b))

val lemma_check (m:interpretation) (a b:expr)
  : Lemma (requires check a b)
          (ensures D.scoped [] a /\ D.scoped [] b /\ equivalent m a b)
