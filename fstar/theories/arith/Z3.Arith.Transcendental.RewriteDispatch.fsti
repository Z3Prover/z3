module Z3.Arith.Transcendental.RewriteDispatch

open Z3.Ast.Syntax
open Z3.Ast.Tags
open FStar.Real
module A = Z3.Arith.Linear.Syntax
module C = Z3.Complex
module D = Z3.Ast.Scope
module T = Z3ArithTranscendentals

#set-options "--fuel 2 --ifuel 0 --z3rlimit 10"

type operation = | Exp | Log | Sin | Cos | Tan
let name (o:operation) : string =
  match o with Exp -> "exp" | Log -> "log" | Sin -> "sin" | Cos -> "cos" | Tan -> "tan"
let tag (o:operation) : decl_kind =
  match o with Exp -> 1201 | Log -> 1202 | Sin -> 1203 | Cos -> 1204 | Tan -> 1205
let declaration (o:operation) : func_decl = {
  decl_name = name o; domain = [A.real_s]; range = A.real_s;
  interp = Some (tag o); int_params = [];
}
let operation_of (f:func_decl) : option operation =
  if f = declaration Exp then Some Exp
  else if f = declaration Log then Some Log
  else if f = declaration Sin then Some Sin
  else if f = declaration Cos then Some Cos
  else if f = declaration Tan then Some Tan
  else None
let unary (o:operation) (x:expr) : expr = App (declaration o) [x]
let number (n:int) : expr =
  App { decl_name = "Real"; domain = []; range = A.real_s;
        interp = Some op_num_rational; int_params = [n; 1] } []
let division_decl : func_decl = {
  decl_name = "/"; domain = [A.real_s; A.real_s]; range = A.real_s;
  interp = Some op_arith_div; int_params = [];
}
let division (x y:expr) : expr = App division_decl [x; y]
let contract (e:expr) : option expr =
  match e with
  | App f [x] ->
    if get_sort x <> A.real_s then None
    else (match operation_of f with
      | Some Exp -> if x = number 0 then Some (number 1) else None
      | Some Log ->
        if x = number 1 then Some (number 0)
        else (match x with
          | App g [y] -> if g = declaration Exp && get_sort y = A.real_s then Some y else None
          | _ -> None)
      | Some Sin -> if x = number 0 then Some (number 0) else None
      | Some Cos -> if x = number 0 then Some (number 1) else None
      | Some Tan ->
        if x = number 0 then Some (number 0)
        else Some (division (unary Sin x) (unary Cos x))
      | None -> None)
  | _ -> None
let check (a b:expr) : bool =
  Some? (arguments_budget 128 [a; b]) &&
  D.scoped [] a && D.scoped [] b && get_sort a = A.real_s && get_sort b = A.real_s &&
  (contract a = Some b || contract b = Some a)

noeq type interpretation = {
  basis:T.analytic_basis;
  quotient:C.quotient;
  outside_log:real -> GTot real;
  atom:expr -> GTot real;
}
let meaning (m:interpretation) (o:operation) (x:real) : GTot real =
  match o with
  | Exp -> T.exp m.basis x | Log -> T.ln m.basis m.outside_log x
  | Sin -> T.sin m.basis x | Cos -> T.cos m.basis x | Tan -> T.tan m.basis m.quotient x
val value (m:interpretation) (e:expr) : GTot real
val lemma_contract (m:interpretation) (a b:expr)
  : Lemma (requires contract a == Some b) (ensures value m a == value m b)
val lemma_check (m:interpretation) (a b:expr)
  : Lemma (requires check a b) (ensures value m a == value m b)
