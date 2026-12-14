module Z3.FiniteField.RewriteDispatch

#set-options "--fuel 2 --ifuel 1 --z3rlimit 20"

open Z3.Ast.Syntax
module U = FStar.UInt32
module L = FStar.List.Tot
module D = Z3.Ast.Scope
module R = Z3.Proof.Clause

type modulus = p:U.t{2 <= U.v p /\ U.v p <= 7}
type residue (p:modulus) = v:U.t{U.v v < U.v p}
type assignment (p:modulus) = expr -> residue p
let field_sort (p:modulus) = SortApp (FiniteFieldSymbol (U.v p)) []

let opcode (p:modulus) (f:func_decl) (args:list expr) : nat =
  let s = field_sort p in
  if f.domain <> L.map get_sort args then 0
  else if f.interp = None && f.range = s then 1
  else if f.interp = Some 500 && f.domain = [] && f.range = s then
    (match f.int_params with [n] -> if 0 <= n && n < U.v p then 500 else 0 | _ -> 0)
  else if f.interp = Some 300 && f.domain = [] && f.range = s then
    (match f.int_params with
     | [q; n] -> if q = U.v p && 0 <= n && n < U.v p then 500 else 0
     | _ -> 0)
  else if f.interp = Some 301 || f.interp = Some 302 ||
          f.interp = Some 303 || f.interp = Some 304 then
    if f.int_params <> [U.v p] || f.range <> s ||
       not (L.for_all (fun a -> get_sort a = s) args) then 0
    else if f.interp = Some 301 && L.length args >= 2 then 501
    else if f.interp = Some 302 && L.length args >= 2 then 502
    else if f.interp = Some 303 && L.length args = 1 then 503
    else if f.interp = Some 304 && L.length args >= 2 then 504
    else 0
  else if f.int_params <> [] then 0
  else if f.range = s && L.for_all (fun a -> get_sort a = s) args then
    if f.interp = Some 501 && args <> [] then 501
    else if f.interp = Some 502 && args <> [] then 502
    else if f.interp = Some 503 && L.length args = 1 then 503
    else if f.interp = Some 504 && args <> [] then 504
    else 0
  else if f = R.eq_decl s then 7
  else if App f args = R.true_expr then 8
  else if App f args = R.false_expr then 9
  else 0

let rec covered (p:modulus) (atoms:list expr) (e:expr)
  : Tot bool (decreases e) =
  match e with
  | App f args ->
    let op = opcode p f args in
    if op = 1 then L.mem e atoms
    else if op = 500 || op = 8 || op = 9 then true
    else if op = 501 || op = 502 || op = 503 || op = 504 || op = 7 then
      covered_args p atoms args
    else false
  | _ -> false
and covered_args (p:modulus) (atoms:list expr) (args:list expr)
  : Tot bool (decreases args) =
  match args with [] -> true | a :: rest -> covered p atoms a && covered_args p atoms rest

let rec collect (p:modulus) (e:expr) (atoms:list expr)
  : Tot (list expr) (decreases e) =
  match e with
  | App f args ->
    if opcode p f args = 1 then
      if L.mem e atoms || L.length atoms >= 3 then atoms else e :: atoms
    else collect_args p args atoms
  | _ -> atoms
and collect_args (p:modulus) (args:list expr) (atoms:list expr)
  : Tot (list expr) (decreases args) =
  match args with [] -> atoms | a :: rest -> collect_args p rest (collect p a atoms)

let rec evaluate (p:modulus) (env:assignment p) (e:expr)
  : Tot (residue p) (decreases e) =
  match e with
  | App f args ->
    let op = opcode p f args in
    if op = 1 then env e
    else if op = 500 then
      (match f.int_params with
       | [n] -> if 0 <= n && n < U.v p then U.uint_to_t n else 0ul
       | [q; n] -> if q = U.v p && 0 <= n && n < U.v p then U.uint_to_t n else 0ul
       | _ -> 0ul)
    else if op = 8 then 1ul
    else if op = 501 || op = 502 || op = 504 then evaluate_args p env op args
    else if op = 503 then
      (match args with [a] -> U.rem (U.sub p (evaluate p env a)) p | _ -> 0ul)
    else if op = 7 then
      (match args with [a; b] -> if evaluate p env a = evaluate p env b then 1ul else 0ul
       | _ -> 0ul)
    else 0ul
  | _ -> 0ul
and evaluate_args (p:modulus) (env:assignment p) (op:nat) (args:list expr)
  : Tot (residue p) (decreases args) =
  match args with
  | [] -> if op = 502 then 1ul else 0ul
  | a :: rest ->
    let x = evaluate p env a in
    let y = evaluate_args p env op rest in
    if op = 502 then U.rem (U.mul x y) p
    else if op = 504 then U.rem (U.add x (U.mul 2ul y)) p
    else U.rem (U.add x y) p

let lookup (p:modulus) (atoms:list expr) (x y z:residue p) (e:expr) : residue p =
  match atoms with
  | [] -> 0ul
  | a :: rest ->
    if e = a then x else
    (match rest with
     | [] -> 0ul
     | b :: rest' ->
       if e = b then y else
       (match rest' with [] -> 0ul | c :: _ -> if e = c then z else 0ul))

let sample (atoms:list expr) (i:nat) : expr =
  match L.nth atoms i with Some a -> a | None -> R.true_expr

val lemma_environment (p:modulus) (atoms:list expr) (e:expr)
                      (left right:assignment p)
  : Lemma (requires covered p atoms e /\
                    (forall (a:expr). L.mem a atoms ==> left a == right a))
          (ensures evaluate p left e == evaluate p right e)

val check_x (p:modulus) (atoms:list expr) (a b:expr) (x:U.t{U.v x <= U.v p})
  : Tot (ok:bool{ok ==> (forall (i j k:residue p).
      U.v x <= U.v i ==>
      evaluate p (lookup p atoms i j k) a == evaluate p (lookup p atoms i j k) b)})

let check_modulus (p:modulus) (a b:expr) =
  let atoms = collect p b (collect p a []) in
  L.length atoms <= 3 && covered p atoms a && covered p atoms b &&
  check_x p atoms a b 0ul

let sort_modulus (s:sort) : U.t =
  match s with
  | SortApp (FiniteFieldSymbol n) [] ->
    if n = 2 then 2ul else if n = 3 then 3ul else if n = 5 then 5ul
    else if n = 7 then 7ul else 0ul
  | _ -> 0ul

let modulus_of (a:expr) : U.t =
  let p = sort_modulus (get_sort a) in
  if p <> 0ul then p else
  match a with
  | App f [x; _] -> if f = R.eq_decl (get_sort x) then sort_modulus (get_sort x) else 0ul
  | _ -> 0ul

let check (a b:expr) =
  let p = modulus_of a in
  if p = 2ul || p = 3ul || p = 5ul || p = 7ul then
    Some? (expression_budget 128 a) && Some? (expression_budget 128 b) &&
    D.scoped [] a && D.scoped [] b && get_sort a = get_sort b &&
    check_modulus p a b
  else false

(* Concrete prime-field operations, for every assignment to all opaque atoms.
   The independent coverage check makes collection merely a search heuristic. *)
val lemma_check (p:modulus) (a b:expr) (env:assignment p)
  : Lemma (requires check a b /\ modulus_of a == p)
          (ensures evaluate p env a == evaluate p env b)
