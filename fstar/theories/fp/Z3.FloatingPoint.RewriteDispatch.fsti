module Z3.FloatingPoint.RewriteDispatch

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

open Z3.Ast.Syntax
module L = FStar.List.Tot
module D = Z3.Ast.Scope
module R = Z3.Proof.Clause
module V = Z3.FloatingPoint.Value

let floating_sort (s:sort) : bool =
  match s with
  | SortApp (FloatSymbol e p) [] -> 2 <= e && e <= 16 && 2 <= p && p <= 128
  | _ -> false

let rounding_sort : sort = SortApp RoundingModeSymbol []

let opcode (f:func_decl) (args:list expr) : nat =
  if f.domain <> L.map get_sort args || f.int_params <> [] then 0
  else match f.interp with
  | Some op ->
    (match args with
     | [] -> if floating_sort f.range && 900 <= op && op <= 904 then op else 0
     | [a] ->
       if not (floating_sort (get_sort a)) then 0
       else if (op = 905 || op = 906) && f.range = get_sort a then op
       else if 912 <= op && op <= 918 && f.range = bool_sort then op
       else 0
     | [a; b] ->
       if not (floating_sort (get_sort a)) || get_sort a <> get_sort b then 0
       else if 907 <= op && op <= 911 && f.range = bool_sort then op
       else if (op = 919 || op = 920) && f.range = get_sort a then op
       else 0
     | _ -> 0)
  | None -> 0

let literal (e:expr) : option V.value =
  match e with
  | App f [] ->
    let op = opcode f [] in
    if op = 900 then Some V.NaN
    else if op = 901 then Some (V.Infinity false)
    else if op = 902 then Some (V.Infinity true)
    else if op = 903 then Some (V.Zero false)
    else if op = 904 then Some (V.Zero true)
    else None
  | _ -> None

let rounding_literal (e:expr) : option nat =
  match e with
  | App f [] ->
    if f.domain = [] && f.range = rounding_sort && f.interp = Some 921 then
      (match f.int_params with [n] -> if 0 <= n && n <= 4 then Some n else None | _ -> None)
    else None
  | _ -> None

let rec constant_float (e:expr) : Tot (option V.value) (decreases e) =
  match literal e with
  | Some v -> Some v
  | None ->
    (match e with
     | App f [a] ->
       let op = opcode f [a] in
       if op = 905 || op = 906 then
         (match constant_float a with
          | Some v -> Some (if op = 905 then V.neg v else V.absolute v)
          | None -> None)
       else None
     | _ -> None)

let constant_bool (e:expr) : option bool =
  if e = R.true_expr then Some true
  else if e = R.false_expr then Some false
  else match e with
  | App f [a] ->
    let op = opcode f [a] in
    if 912 <= op && op <= 918 then
      (match constant_float a with Some v -> Some (V.predicate op v) | _ -> None)
    else None
  | App f [a; b] ->
    let op = opcode f [a; b] in
    if 907 <= op && op <= 911 then
      (match constant_float a, constant_float b with
       | Some x, Some y -> Some (V.comparison op x y)
       | _, _ -> None)
    else if f = R.eq_decl (get_sort a) && get_sort a = get_sort b then
      if floating_sort (get_sort a) then
        (match constant_float a, constant_float b with
         | Some x, Some y -> Some (x = y)
         | _, _ -> None)
      else if get_sort a = rounding_sort then
        (match rounding_literal a, rounding_literal b with
         | Some x, Some y -> Some (x = y)
         | _, _ -> None)
      else None
    else None
  | _ -> None

let directed (a b:expr) : bool =
  match a with
  | App f [x] ->
    let op = opcode f [x] in
    (match x with
     | App g [y] ->
       if op = 905 && opcode g [y] = 905 then b = y
       else op = 906 && opcode g [y] = 906 && b = x
     | _ -> false)
  | App f [x; y] ->
    let op = opcode f [x; y] in
    if op = 919 || op = 920 then
      (literal x = Some V.NaN && b = y) || (literal y = Some V.NaN && b = x)
    else if 907 <= op && op <= 911 then
      if literal x = Some V.NaN || literal y = Some V.NaN ||
         ((op = 907 || op = 909) && x = y) then b = R.false_expr
      else if op = 909 || op = 910 then
        (match b with
         | App g [u; v] -> u = y && v = x && opcode g [u; v] = op - 2
         | _ -> false)
      else false
    else false
  | _ -> false

let constant_equal (a b:expr) : bool =
  if floating_sort (get_sort a) then
    (match constant_float a, constant_float b with Some x, Some y -> x = y | _, _ -> false)
  else
    (match constant_bool a, constant_bool b with Some x, Some y -> x = y | _, _ -> false)

let check (a b:expr) : bool =
  get_sort a = get_sort b && (floating_sort (get_sort a) || get_sort a = bool_sort) &&
  Some? (arguments_budget 256 [a; b]) && D.scoped [] a && D.scoped [] b &&
  (constant_equal a b || directed a b || directed b a)

(* Non-NaN min/max and every unsupported operation remain arbitrary. This
   overapproximates their choices, including opposite signed-zero ties. *)
noeq type interpretation = {
  floating: expr -> GTot V.value;
  boolean: expr -> GTot bool;
  rounding: expr -> GTot int;
}

val number (m:interpretation) (e:expr) : GTot V.value
val truth (m:interpretation) (e:expr) : GTot bool

let equivalent (m:interpretation) (a b:expr) : prop =
  if floating_sort (get_sort a) then number m a == number m b
  else truth m a == truth m b

val lemma_check (m:interpretation) (a b:expr)
  : Lemma (requires check a b) (ensures equivalent m a b)
