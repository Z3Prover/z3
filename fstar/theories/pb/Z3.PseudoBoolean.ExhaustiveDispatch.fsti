module Z3.PseudoBoolean.ExhaustiveDispatch

#set-options "--fuel 2 --ifuel 1 --z3rlimit 20"

open Z3.Ast.Syntax
module L = FStar.List.Tot
module D = Z3.Ast.Scope
module R = Z3.Proof.Clause

type assignment = expr -> bool

let bounded (n:int) = -128 <= n && n <= 128
let rec rational_parameters (params:list int) (count:nat) : Tot bool (decreases params) =
  match params with
  | [] -> count = 0
  | n :: d :: rest ->
    count > 0 && bounded n && d > 0 && d <= 128 &&
    rational_parameters rest (count - 1)
  | _ -> false
let pb_parameters (f:func_decl) (args:list expr) : list int =
  if f.interp = Some 503 || f.interp = Some 504 then
    match f.int_params with
    | [k] -> k :: L.map (fun _ -> 1) args
    | _ -> []
  else f.int_params

let pb_opcode (f:func_decl) : nat =
  if f.interp = Some 520 && f.decl_name = "pbge.rational" then 561
  else if f.interp = Some 521 && f.decl_name = "pble.rational" then 560
  else if f.interp = Some 522 && f.decl_name = "pbeq.rational" then 562
  else if f.interp = Some 550 || (f.interp = Some 501 && f.decl_name = "pble") then 550
  else if f.interp = Some 551 || (f.interp = Some 500 && f.decl_name = "pbge") then 551
  else if f.interp = Some 552 || (f.interp = Some 502 && f.decl_name = "pbeq") then 552
  else if (f.interp = Some 503 && f.decl_name = "at-least") ||
          (f.interp = Some 504 && f.decl_name = "at-most") then
    match f.int_params with
    | [k] -> if k >= 0 then (if f.interp = Some 503 then 551 else 550) else 0
    | _ -> 0
  else 0

let opcode (f:func_decl) (args:list expr) : nat =
  if f.domain <> L.map get_sort args || f.range <> bool_sort ||
     not (L.for_all (fun a -> get_sort a = bool_sort) args) then 0
  else if pb_opcode f = 560 || pb_opcode f = 561 || pb_opcode f = 562 then
    if L.length args <= 8 && rational_parameters f.int_params (L.length args + 1)
    then pb_opcode f else 0
  else if pb_opcode f <> 0 then
    (match pb_parameters f args with
     | k :: coefficients ->
       if bounded k && L.length args <= 8 && L.length coefficients = L.length args &&
          L.for_all bounded coefficients then
         pb_opcode f
       else 0
     | _ -> 0)
  else if f.int_params <> [] then 0
  else if f.interp = None && args = [] then 1000
  else if App f args = R.true_expr then 8
  else if App f args = R.false_expr then 9
  else if f = R.not_decl && L.length args = 1 then 1
  else if f = R.and_decl args then 13
  else if f = R.or_decl args then 14
  else if f = R.eq_decl bool_sort && L.length args = 2 then 7
  else 0

let rec covered (atoms:list expr) (e:expr) : Tot bool (decreases e) =
  match e with
  | App f args ->
    let op = opcode f args in
    if op = 1000 then L.mem e atoms
    else if op = 8 || op = 9 then true
    else if op = 1 || op = 7 || op = 13 || op = 14 ||
            op = 550 || op = 551 || op = 552 ||
            op = 560 || op = 561 || op = 562 then covered_args atoms args
    else false
  | _ -> false
and covered_args (atoms:list expr) (args:list expr) : Tot bool (decreases args) =
  match args with [] -> true | a :: rest -> covered atoms a && covered_args atoms rest

let rec collect (e:expr) (atoms:list expr) : Tot (list expr) (decreases e) =
  match e with
  | App f args ->
    if opcode f args = 1000 then
      if L.mem e atoms || L.length atoms >= 3 then atoms else e :: atoms
    else collect_args args atoms
  | _ -> atoms
and collect_args (args:list expr) (atoms:list expr) : Tot (list expr) (decreases args) =
  match args with [] -> atoms | a :: rest -> collect_args rest (collect a atoms)

let rec evaluate (env:assignment) (e:expr) : Tot bool (decreases e) =
  match e with
  | App f args ->
    let op = opcode f args in
    if op = 1000 then env e
    else if op = 8 then true
    else if op = 1 then
      (match args with [a] -> not (evaluate env a) | _ -> false)
    else if op = 7 then
      (match args with [a; b] -> evaluate env a = evaluate env b | _ -> false)
    else if op = 13 || op = 14 then evaluate_args env op args
    else if op = 550 || op = 551 || op = 552 then
      (match pb_parameters f args with
       | k :: coefficients ->
         let value = weighted env coefficients args in
         if op = 550 then value <= k else if op = 551 then value >= k else value = k
       | _ -> false)
    else if op = 560 || op = 561 || op = 562 then
      (match f.int_params with
       | n :: d :: coefficients ->
         let value, denominator = rational_weighted env coefficients args in
         let lhs = value * d in
         let rhs = n * denominator in
         if op = 560 then lhs <= rhs else if op = 561 then lhs >= rhs else lhs = rhs
       | _ -> false)
    else false
  | _ -> false
and evaluate_args (env:assignment) (op:nat) (args:list expr)
  : Tot bool (decreases args) =
  match args with
  | [] -> op = 13
  | a :: rest ->
    let x = evaluate env a in
    let y = evaluate_args env op rest in
    if op = 13 then x && y else x || y
and weighted (env:assignment) (coefficients:list int) (args:list expr)
  : Tot int (decreases args) =
  match args, coefficients with
  | a :: rest, c :: coefficients' ->
    (if evaluate env a then c else 0) + weighted env coefficients' rest
  | _ -> 0
and rational_weighted (env:assignment) (coefficients:list int) (args:list expr)
  : Tot (int & int) (decreases args) =
  match args, coefficients with
  | a :: rest, n :: d :: coefficients' ->
    let tail, denominator = rational_weighted env coefficients' rest in
    ((if evaluate env a then n * denominator else 0) + tail * d, d * denominator)
  | _, _ -> (0, 1)

let lookup (atoms:list expr) (x y z:bool) (e:expr) : bool =
  match atoms with
  | [] -> false
  | a :: rest ->
    if e = a then x else
    (match rest with
     | [] -> false
     | b :: rest' ->
       if e = b then y else
       (match rest' with [] -> false | c :: _ -> if e = c then z else false))

let sample (atoms:list expr) (i:nat) : expr =
  match L.nth atoms i with Some a -> a | None -> R.true_expr

let agrees (atoms:list expr) (a b:expr) (x y z:bool) =
  evaluate (lookup atoms x y z) a = evaluate (lookup atoms x y z) b

let cube (atoms:list expr) (a b:expr) =
  agrees atoms a b false false false && agrees atoms a b false false true &&
  agrees atoms a b false true false && agrees atoms a b false true true &&
  agrees atoms a b true false false && agrees atoms a b true false true &&
  agrees atoms a b true true false && agrees atoms a b true true true

let check (a b:expr) =
  if Some? (expression_budget 128 a) && Some? (expression_budget 128 b) &&
     D.scoped [] a && D.scoped [] b && get_sort a = bool_sort && get_sort b = bool_sort then
    let atoms = collect b (collect a []) in
    L.length atoms <= 3 && covered atoms a && covered atoms b && cube atoms a b
  else false

val lemma_environment (atoms:list expr) (e:expr) (left right:assignment)
  : Lemma (requires covered atoms e /\
                    (forall (a:expr). L.mem a atoms ==> left a == right a))
          (ensures evaluate left e == evaluate right e)

val lemma_check (a b:expr) (env:assignment)
  : Lemma (requires check a b) (ensures evaluate env a == evaluate env b)

#push-options "--z3rlimit 10"
val lemma_rational_denominator (env:assignment) (coefficients:list int) (args:list expr)
  : Lemma (requires rational_parameters coefficients (L.length args))
    (ensures snd (rational_weighted env coefficients args) > 0)
#pop-options
