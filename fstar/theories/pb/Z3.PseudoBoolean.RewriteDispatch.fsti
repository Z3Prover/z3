module Z3.PseudoBoolean.RewriteDispatch

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

open Z3.Ast.Syntax
module L = FStar.List.Tot
module T = Z3.Bool.TruthTable
module B = Z3.Bool.Syntax
module D = Z3.Ast.Scope

type comparison = | AtLeast | AtMost | Exactly
type formula =
  | Atom : e:expr -> formula
  | Constant : b:bool -> formula
  | Negate : x:formula -> formula
  | Nary : op:T.nary_op -> args:list formula -> formula
  | Equal : x:formula -> y:formula -> formula
  | Implies : x:formula -> y:formula -> formula
  | Choose : c:formula -> t:formula -> u:formula -> formula
  | Weighted : op:comparison -> bound:int -> coefficients:list int -> args:list formula -> formula

let compare (op:comparison) (sum bound:int) =
  match op with AtLeast -> sum >= bound | AtMost -> sum <= bound | Exactly -> sum = bound

let rec ones (n:nat) : Tot (list int) (decreases n) =
  if n = 0 then [] else 1 :: ones (n - 1)

let constraint_parts (f:func_decl) (args:list expr) : option (comparison & int & list int) =
  if f.range <> bool_sort || not (T.bool_domain f.domain) ||
     not (sorts_match args f.domain) || L.length f.domain <> L.length args ||
     L.length args > 4 then None
  else match f.int_params with
  | k :: cs ->
    if f.interp = Some 500 && f.decl_name = "pbge" && L.length cs = L.length args
    then Some (AtLeast, k, cs)
    else if f.interp = Some 501 && f.decl_name = "pble" && L.length cs = L.length args
    then Some (AtMost, k, cs)
    else if f.interp = Some 502 && f.decl_name = "pbeq" && L.length cs = L.length args
    then Some (Exactly, k, cs)
    else if f.interp = Some 503 && f.decl_name = "at-least" && cs = [] && k >= 0
    then Some (AtLeast, k, ones (L.length args))
    else if f.interp = Some 504 && f.decl_name = "at-most" && cs = [] && k >= 0
    then Some (AtMost, k, ones (L.length args))
    else None
  | [] -> None

let rec parse (e:expr) : Tot formula (decreases e) =
  match e with
  | App f args ->
    (match constraint_parts f args with
     | Some (op, k, cs) -> Weighted op k cs (parse_args args)
     | None ->
       match B.native_bool_op f args, args with
       | T.BTrue, _ -> Constant true
       | T.BFalse, _ -> Constant false
       | T.BNary op, _ -> Nary op (parse_args args)
       | T.BNot, [x] -> Negate (parse x)
       | T.BEq, [x; y] -> Equal (parse x) (parse y)
       | T.BImplies, [x; y] -> Implies (parse x) (parse y)
       | T.BIte, [c; t; u] -> Choose (parse c) (parse t) (parse u)
       | _, _ -> Atom e)
  | _ -> Atom e
and parse_args (args:list expr) : Tot (list formula) (decreases args) =
  match args with [] -> [] | x :: xs -> parse x :: parse_args xs

let rec weighted (op:comparison) (k:int) (cs:list int) (args:list T.skeleton)
  : Tot T.skeleton (decreases cs) =
  match cs, args with
  | c :: rest, x :: xs ->
    T.boolean_ite x (weighted op (k - c) rest xs) (weighted op k rest xs)
  | _, _ -> T.Bool (compare op 0 k)

let rec compile (e:formula) : Tot T.skeleton (decreases e) =
  match e with
  | Atom a -> T.Atom a
  | Constant b -> T.Bool b
  | Negate x -> T.Not (compile x)
  | Nary op args -> T.Nary op (compile_args args)
  | Equal x y -> T.Eq (compile x) (compile y)
  | Implies x y -> T.Implies (compile x) (compile y)
  | Choose c t u -> T.boolean_ite (compile c) (compile t) (compile u)
  | Weighted op k cs args -> weighted op k cs (compile_args args)
and compile_args (args:list formula) : Tot (list T.skeleton) (decreases args) =
  match args with [] -> [] | x :: xs -> compile x :: compile_args xs

let rec eval (rho:expr -> GTot bool) (e:formula) : GTot bool (decreases e) =
  match e with
  | Atom a -> rho a
  | Constant b -> b
  | Negate x -> not (eval rho x)
  | Nary op args -> eval_args rho op args
  | Equal x y -> eval rho x = eval rho y
  | Implies x y -> not (eval rho x) || eval rho y
  | Choose c t u -> if eval rho c then eval rho t else eval rho u
  | Weighted op k cs args -> compare op (sum rho cs args) k
and eval_args (rho:expr -> GTot bool) (op:T.nary_op) (args:list formula)
  : GTot bool (decreases args) =
  match args with
  | [] -> T.neutral op
  | x :: xs -> T.combine op (eval rho x) (eval_args rho op xs)
and sum (rho:expr -> GTot bool) (cs:list int) (args:list formula)
  : GTot int (decreases args) =
  match cs, args with
  | c :: rest, x :: xs -> (if eval rho x then c else 0) + sum rho rest xs
  | _, _ -> 0

let rec depth (fuel:nat) (es:list expr) : Tot bool (decreases %[fuel; es]) =
  match es with
  | [] -> true
  | e :: rest ->
    fuel > 0 &&
    (match e with App _ args -> depth (fuel - 1) args | _ -> true) &&
    depth fuel rest

let check (s t:expr) : bool =
  if get_sort s <> bool_sort || get_sort t <> bool_sort ||
     not (D.scoped [] s && D.scoped [] t) ||
     not (Some? (arguments_budget 64 [s; t])) || not (depth 4 [s; t]) then false
  else
    let a = compile (parse s) in
    let b = compile (parse t) in
    let atoms = T.unique (L.append (T.support a) (T.support b)) in
    L.length atoms <= 3 && T.check_rows atoms (fun _ -> false) a b

val lemma_compile (rho:expr -> GTot bool) (e:formula)
  : Lemma (T.geval rho (compile e) == eval rho e)
val lemma_check (rho:expr -> GTot bool) (s t:expr)
  : Lemma (requires check s t)
          (ensures D.scoped [] s /\ D.scoped [] t /\
                   eval rho (parse s) == eval rho (parse t))
