module Z3.Arith.Transcendental.RewriteDispatch

open Z3.Ast.Syntax
open Z3.Ast.Tags
open FStar.Real
module A = Z3.Arith.Linear.Syntax
module C = Z3.Complex
module D = Z3.Ast.Scope
module T = Z3ArithTranscendentals

#set-options "--fuel 2 --ifuel 0 --z3rlimit 10"

type operation =
  | Exp | Log | Sin | Cos | Tan | Asin | Acos | Atan
  | Sinh | Cosh | Tanh | Asinh | Acosh | Atanh
let name (o:operation) : string =
  match o with
  | Exp -> "exp" | Log -> "log" | Sin -> "sin" | Cos -> "cos" | Tan -> "tan"
  | Asin -> "asin" | Acos -> "acos" | Atan -> "atan"
  | Sinh -> "sinh" | Cosh -> "cosh" | Tanh -> "tanh"
  | Asinh -> "asinh" | Acosh -> "acosh" | Atanh -> "atanh"
let tag (o:operation) : decl_kind =
  match o with
  | Exp -> 1201 | Log -> 1202 | Sin -> 1203 | Cos -> 1204 | Tan -> 1205
  | Asin -> 1206 | Acos -> 1207 | Atan -> 1208
  | Sinh -> 1209 | Cosh -> 1210 | Tanh -> 1211
  | Asinh -> 1212 | Acosh -> 1213 | Atanh -> 1214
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
  else if f = declaration Asin then Some Asin
  else if f = declaration Acos then Some Acos
  else if f = declaration Atan then Some Atan
  else if f = declaration Sinh then Some Sinh
  else if f = declaration Cosh then Some Cosh
  else if f = declaration Tanh then Some Tanh
  else if f = declaration Asinh then Some Asinh
  else if f = declaration Acosh then Some Acosh
  else if f = declaration Atanh then Some Atanh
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
type arithmetic = | Add | Subtract | Multiply
let arithmetic_decl (o:arithmetic) : func_decl = {
  decl_name = (match o with Add -> "+" | Subtract -> "-" | Multiply -> "*");
  domain = [A.real_s; A.real_s]; range = A.real_s;
  interp = Some (match o with Add -> op_arith_add | Subtract -> op_arith_sub | Multiply -> op_arith_mul);
  int_params = [];
}
let binary (o:arithmetic) (x y:expr) : expr = App (arithmetic_decl o) [x; y]
let negation_decl : func_decl = {
  decl_name = "-"; domain = [A.real_s]; range = A.real_s;
  interp = Some op_arith_sub; int_params = [];
}
let negate (x:expr) : expr = App negation_decl [x]
let arithmetic_meaning (o:arithmetic) (x y:real) : real =
  match o with Add -> x +. y | Subtract -> x -. y | Multiply -> x *. y
let pi_decl : func_decl = {
  decl_name = "pi"; domain = []; range = A.real_s; interp = Some 1200; int_params = [];
}
let pi_term : expr = App pi_decl []
let half : expr =
  App { decl_name = "Real"; domain = []; range = A.real_s;
        interp = Some op_num_rational; int_params = [1; 2] } []
let half_pi : expr = binary Multiply half pi_term
let two_pi : expr = binary Multiply (number 2) pi_term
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
      | _ -> None)
  | _ -> None
let angle_contract (e:expr) : option expr =
  match e with
  | App f [x] ->
    (match operation_of f with
     | Some Sin ->
       if x = half_pi then Some (number 1)
       else if x = pi_term || x = two_pi then Some (number 0) else None
     | Some Cos ->
       if x = half_pi then Some (number 0)
       else if x = pi_term then Some (number (-1))
       else if x = two_pi then Some (number 1) else None
     | Some Tan -> if x = pi_term || x = two_pi then Some (number 0) else None
     | _ -> None)
  | _ -> None
// Native leaves retain the unreduced subtraction operand.
let period_contract (e:expr) : option expr =
  match e with
  | App f [x] ->
    if get_sort x <> A.real_s then None
    else (match operation_of f with
     | Some Sin -> Some (unary Sin (binary Subtract x two_pi))
     | Some Cos -> Some (unary Cos (binary Subtract x two_pi))
     | Some Tan -> Some (unary Tan (binary Subtract x two_pi))
     | _ -> None)
  | _ -> None
let phase_contract (e:expr) : option expr =
  match e with
  | App f [x] ->
    if get_sort x <> A.real_s then None
    else (match operation_of f with
     | Some Sin -> Some (unary Cos (binary Subtract x half_pi))
     | Some Cos -> Some (binary Multiply (number (-1)) (unary Sin (binary Subtract x half_pi)))
     | _ -> None)
  | _ -> None
let unit_literal (e:expr) : bool =
  e = number (-1) || e = number 0 || e = number 1 || e = half
let open_unit_literal (e:expr) : bool = e = number 0 || e = half
let acosh_literal (e:expr) : bool = e = number 1 || e = number 2
let inverse_contract (e:expr) : option expr =
  match e with
  | App f [x] ->
    if get_sort x <> A.real_s then None
    else (match operation_of f with
      | Some outer ->
        if x = number 0 then
          (match outer with
           | Asin | Atan | Sinh | Tanh | Asinh | Atanh -> Some (number 0)
           | Acos -> Some half_pi
           | Cosh -> Some (number 1)
           | _ -> None)
        else if x = number 1 && (outer = Acos || outer = Acosh) then Some (number 0)
        else (match x with
         | App g [y] ->
           if get_sort y <> A.real_s then None
           else if outer = Sin && g = declaration Asin && unit_literal y then Some y
           else if outer = Cos && g = declaration Acos && unit_literal y then Some y
           else if outer = Tan && g = declaration Atan then Some y
           else if outer = Sinh && g = declaration Asinh then Some y
           else if outer = Cosh && g = declaration Acosh && acosh_literal y then Some y
           else if outer = Tanh && g = declaration Atanh && open_unit_literal y then Some y
           else None
         | _ -> None)
      | _ -> None)
  | _ -> None
let fraction (n:int) (d:pos) : expr =
  App { decl_name = "Real"; domain = []; range = A.real_s;
        interp = Some op_num_rational; int_params = [n; d] } []
let scaled_pi (n:int) (d:pos) : expr = binary Multiply (fraction n d) pi_term
let special_contract (e:expr) : option expr =
  match e with
  | App f [x] ->
    (match operation_of f with
     | Some Sin -> if x = scaled_pi 1 6 then Some half else None
     | Some Cos -> if x = scaled_pi 1 3 then Some half else None
     | Some Asin -> if x = number 1 then Some half_pi else None
     | Some Acos -> if x = number (-1) then Some pi_term else None
     | Some Atan -> if x = number 1 then Some (scaled_pi 1 4) else None
     | _ -> None)
  | _ -> None
let parity_contract (e:expr) : option expr =
  match e with
  | App f [App g [k; y]] ->
    if g <> arithmetic_decl Multiply || k <> number (-1) || get_sort y <> A.real_s then None
    else (match operation_of f with
      | Some Cosh -> Some (unary Cosh y)
      | Some Asin -> Some (binary Multiply k (unary Asin y))
      | Some Atan -> Some (binary Multiply k (unary Atan y))
      | Some Sinh -> Some (binary Multiply k (unary Sinh y))
      | Some Tanh -> Some (binary Multiply k (unary Tanh y))
      | _ -> None)
  | _ -> None
let unary_parity_contract (e:expr) : option expr =
  match parity_contract e with
  | Some (App f [k; y]) ->
    if f = arithmetic_decl Multiply && k = number (-1) && get_sort y = A.real_s
    then Some (negate y) else None
  | _ -> None
let forward (a b:expr) : bool =
  contract a = Some b || angle_contract a = Some b ||
  period_contract a = Some b || phase_contract a = Some b || inverse_contract a = Some b ||
  special_contract a = Some b || parity_contract a = Some b || unary_parity_contract a = Some b
let check (a b:expr) : bool =
  Some? (arguments_budget 128 [a; b]) &&
  D.scoped [] a && D.scoped [] b && get_sort a = A.real_s && get_sort b = A.real_s &&
  (forward a b || forward b a)

noeq type interpretation = {
  basis:T.analytic_basis;
  principal:T.principal_basis basis;
  quotient:C.quotient;
  outside_log:real -> GTot real;
  outside_asin:real -> GTot real;
  outside_acos:real -> GTot real;
  outside_acosh:real -> GTot real;
  outside_atanh:real -> GTot real;
  atom:expr -> GTot real;
}
let meaning (m:interpretation) (o:operation) (x:real) : GTot real =
  match o with
  | Exp -> T.exp m.basis x | Log -> T.ln m.basis m.outside_log x
  | Sin -> T.sin m.basis x | Cos -> T.cos m.basis x | Tan -> T.tan m.basis m.quotient x
  | Asin -> T.asin m.basis m.principal m.outside_asin x
  | Acos -> T.acos m.basis m.principal m.outside_acos x
  | Atan -> T.atan m.basis m.principal x
  | Sinh -> T.sinh m.basis x | Cosh -> T.cosh m.basis x
  | Tanh -> T.tanh m.basis m.quotient x
  | Asinh -> T.asinh m.basis x
  | Acosh -> T.acosh m.basis m.outside_acosh x
  | Atanh -> T.atanh m.basis m.outside_atanh x
val value (m:interpretation) (e:expr) : GTot real
val lemma_contract (m:interpretation) (a b:expr)
  : Lemma (requires contract a == Some b) (ensures value m a == value m b)
val lemma_check (m:interpretation) (a b:expr)
  : Lemma (requires check a b) (ensures value m a == value m b)
