module Z3.Complex.Syntax

open Z3.Ast.Syntax
open Z3.Ast.Tags
module A = Z3.Arith.Linear.Syntax
module R = Z3.Proof.Clause

#set-options "--fuel 2 --ifuel 0 --z3rlimit 10"

let complex_s : sort = SortApp (ExtensionSymbol 1100 0) []
let real_s : sort = A.real_s
let make_decl : func_decl = {
  decl_name = "complex.make"; domain = [real_s; real_s]; range = complex_s;
  interp = Some 1100; int_params = [];
}
let projection_decl (imaginary:bool) : func_decl = {
  decl_name = (if imaginary then "complex.imag" else "complex.real");
  domain = [complex_s]; range = real_s;
  interp = Some (if imaginary then 1102 else 1101); int_params = [];
}
let negative_decl : func_decl = {
  decl_name = "-"; domain = [complex_s]; range = complex_s;
  interp = Some op_arith_sub; int_params = [];
}
let ite_decl (s:sort) : func_decl = {
  decl_name = "if"; domain = [bool_sort; s; s]; range = s;
  interp = Some op_ite; int_params = [];
}
type operation = | Add | Subtract | Multiply | Divide
let name (o:operation) : string =
  match o with Add -> "+" | Subtract -> "-" | Multiply -> "*" | Divide -> "/"
let tag (o:operation) : decl_kind =
  match o with
  | Add -> op_arith_add | Subtract -> op_arith_sub | Multiply -> op_arith_mul | Divide -> op_arith_div
let binary_decl (o:operation) (a b result:sort) : func_decl = {
  decl_name = name o; domain = [a; b]; range = result; interp = Some (tag o); int_params = [];
}
let real_binary (o:operation) (a b:expr) : expr =
  App (binary_decl o real_s real_s real_s) [a; b]
let real_negative (a:expr) : expr =
  App { negative_decl with domain = [real_s]; range = real_s } [a]
let real_zero : expr =
  App { decl_name = "Real"; domain = []; range = real_s;
        interp = Some op_num_rational; int_params = [0; 1] } []
let make (a b:expr) : expr = App make_decl [a; b]
let project (imaginary:bool) (e:expr) : expr = App (projection_decl imaginary) [e]
let operand_sort (s:sort) : bool = s = real_s || s = complex_s
let make_parts (e:expr) : option (expr & expr) =
  match e with
  | App f [a; b] ->
    if f = make_decl && get_sort a = real_s && get_sort b = real_s then Some (a, b) else None
  | _ -> None
let projection_parts (e:expr) : option (bool & expr) =
  match e with
  | App f [a] ->
    if get_sort a <> complex_s then None
    else if f = projection_decl false then Some (false, a)
    else if f = projection_decl true then Some (true, a)
    else None
  | _ -> None
let binary_parts (e:expr) : option (operation & expr & expr) =
  match e with
  | App f [a; b] ->
    let x = get_sort a in
    let y = get_sort b in
    if not (operand_sort x && operand_sort y && (x = complex_s || y = complex_s)) then None
    else if f = binary_decl Add x y complex_s then Some (Add, a, b)
    else if f = binary_decl Subtract x y complex_s then Some (Subtract, a, b)
    else if f = binary_decl Multiply x y complex_s then Some (Multiply, a, b)
    else if f = binary_decl Divide x y complex_s then Some (Divide, a, b)
    else None
  | _ -> None
let part (imaginary:bool) (e:expr) : expr =
  if get_sort e = real_s then (if imaginary then real_zero else e)
  else match make_parts e with
  | Some (a, b) -> if imaginary then b else a
  | None -> project imaginary e
let components (o:operation) (a b c d:expr) : (expr & expr) =
  match o with
  | Add -> (real_binary Add a c, real_binary Add b d)
  | Subtract -> (real_binary Subtract a c, real_binary Subtract b d)
  | Multiply ->
    (real_binary Subtract (real_binary Multiply a c) (real_binary Multiply b d),
     real_binary Add (real_binary Multiply a d) (real_binary Multiply b c))
  | Divide ->
    let denominator = real_binary Add (real_binary Multiply c c) (real_binary Multiply d d) in
    (real_binary Divide (real_binary Add (real_binary Multiply a c) (real_binary Multiply b d)) denominator,
     real_binary Divide (real_binary Subtract (real_binary Multiply b c) (real_binary Multiply a d)) denominator)
let contract (e:expr) : option expr =
  match binary_parts e with
  | Some (o, x, y) ->
    let a, b = components o (part false x) (part true x) (part false y) (part true y) in
    Some (make a b)
  | None ->
    (match e with
     | App f [x] ->
       if f = negative_decl && get_sort x = complex_s
       then Some (make (real_negative (part false x)) (real_negative (part true x)))
       else (match projection_parts e with
             | Some (imaginary, z) ->
               (match make_parts z with Some (a, b) -> Some (if imaginary then b else a) | None -> None)
             | None -> None)
     | App f [x; y] ->
       if f = R.eq_decl complex_s && get_sort x = complex_s && get_sort y = complex_s then
         let re = App (R.eq_decl real_s) [project false x; project false y] in
         let im = App (R.eq_decl real_s) [project true x; project true y] in
         Some (App (R.and_decl [re; im]) [re; im])
       else None
     | _ -> None)
