module Z3.Array.RewriteDispatch

open Z3.Ast.Syntax
module D = Z3.Ast.Scope
module R = Z3.Proof.Clause
module A = Z3.Array.Semantics
module I = FStar.IndefiniteDescription

let integer_sort = SortApp IntSymbol []
let array_sort = ArraySort [integer_sort] integer_sort

type operation =
  | Read : a:expr -> i:expr -> operation
  | Write : a:expr -> i:expr -> v:expr -> operation
  | Constant : v:expr -> operation
  | Equal : a:expr -> b:expr -> operation
  | Choose : c:expr -> t:expr -> u:expr -> operation
  | Integer : n:int -> operation
  | Other

let read_decl : func_decl =
  { decl_name = "select"; domain = [array_sort; integer_sort]; range = integer_sort;
    interp = Some 3; int_params = [] }
let write_decl : func_decl =
  { decl_name = "store"; domain = [array_sort; integer_sort; integer_sort]; range = array_sort;
    interp = Some 4; int_params = [] }
let constant_decl : func_decl =
  { decl_name = "const"; domain = [integer_sort]; range = array_sort;
    interp = Some 32; int_params = [] }
let choose_decl : func_decl =
  { decl_name = "if"; domain = [bool_sort; integer_sort; integer_sort]; range = integer_sort;
    interp = Some 19; int_params = [] }

let view (e:expr) : operation =
  match e with
  | App f [] ->
    (match f.int_params with
     | [n; 1] ->
       if f = { decl_name = "Int"; domain = []; range = integer_sort;
                interp = Some 22; int_params = [n; 1] }
       then Integer n else Other
     | _ -> Other)
  | App f [v] ->
    if f = constant_decl && get_sort v = integer_sort then Constant v else Other
  | App f [a; i] ->
    if f = read_decl && get_sort a = array_sort && get_sort i = integer_sort
    then Read a i
    else if get_sort a = get_sort i &&
            (get_sort a = integer_sort || get_sort a = array_sort) &&
            f = R.eq_decl (get_sort a)
    then Equal a i else Other
  | App f [a; i; v] ->
    if f = write_decl && get_sort a = array_sort &&
       get_sort i = integer_sort && get_sort v = integer_sort then Write a i v
    else if f = choose_decl && get_sort a = bool_sort &&
            get_sort i = integer_sort && get_sort v = integer_sort
    then Choose a i v else Other
  | _ -> Other

let read (a i:expr) = App read_decl [a; i]
let write (a i v:expr) = App write_decl [a; i; v]

let distinct (i j:expr) =
  match view i, view j with Integer m, Integer n -> m <> n | _, _ -> false

let shadow_base (a i:expr) : option expr =
  match view a with Write base j _ -> if i = j then Some base else None | _ -> None

let rewrite_read (a i:expr) : option expr =
  match view a with
  | Write base j v ->
    if i = j then Some v
    else if distinct i j then Some (read base i)
    else Some (App choose_decl [R.mk_eq_expr j i; v; read base i])
  | Constant v -> Some v
  | _ -> None

let rewrite_write (a i v:expr) : option expr =
  if view v = Read a i then Some a else
  match view a with
  | Constant w -> if v = w then Some a else None
  | Write base j w ->
    if i = j then Some (write base i v) else
    (match shadow_base base i with
     | Some original -> Some (write (write original j w) i v)
     | _ -> if distinct i j then Some (write (write base i v) j w) else None)
  | _ -> None

let rewrite_equality (a b:expr) : option expr =
  match view a, view b with
  | Constant v, Constant w -> Some (R.mk_eq_expr v w)
  | Write base i v, _ ->
    if base = b then Some (R.mk_eq_expr (read base i) v) else None
  | _, Write base i v ->
    if base = a then Some (R.mk_eq_expr (read base i) v) else None
  | _, _ -> None

let rewrite (e:expr) : option expr =
  match view e with
  | Read a i -> rewrite_read a i
  | Write a i v -> rewrite_write a i v
  | Equal a b -> rewrite_equality a b
  | _ -> None

let matches (a b:expr) =
  a = b || (match view a, view b with
            | Equal x y, Equal u v -> x = v && y = u
            | _, _ -> false)

let check (a b:expr) =
  Some? (expression_budget 128 a) && Some? (expression_budget 128 b) &&
  D.scoped [] a && D.scoped [] b && get_sort a = get_sort b &&
  ((match rewrite a with Some r -> matches r b | None -> false) ||
   (match rewrite b with Some r -> matches r a | None -> false))

(* Only primitive operations are interpreted; rewrite equations are proved. *)
let faithful (arrays:expr -> GTot (A.arr int int))
             (value:expr -> GTot int) (truth:expr -> GTot prop) : GTot prop =
  forall e.
    match view e with
    | Read a i -> value e == A.select (arrays a) (value i)
    | Write a i v -> arrays e == A.store (arrays a) (value i) (value v)
    | Constant v -> arrays e == A.const_arr (value v)
    | Equal a b ->
      (truth e <==> (if get_sort a = array_sort then arrays a == arrays b else value a == value b))
    | Choose c t u ->
      value e == (if I.strong_excluded_middle (truth c) then value t else value u)
    | Integer n -> value e == n
    | Other -> True

let equivalent (arrays:expr -> GTot (A.arr int int))
               (value:expr -> GTot int) (truth:expr -> GTot prop) (a b:expr) : GTot prop =
  if get_sort a = array_sort then arrays a == arrays b
  else if get_sort a = bool_sort then truth a <==> truth b
  else value a == value b

val lemma_rewrite (arrays:expr -> GTot (A.arr int int))
                  (value:expr -> GTot int) (truth:expr -> GTot prop) (e r:expr)
  : Lemma (requires faithful arrays value truth /\ rewrite e == Some r)
          (ensures get_sort e == get_sort r /\ equivalent arrays value truth e r)

val lemma_check (arrays:expr -> GTot (A.arr int int))
                (value:expr -> GTot int) (truth:expr -> GTot prop) (a b:expr)
  : Lemma (requires faithful arrays value truth /\ check a b)
          (ensures equivalent arrays value truth a b)
