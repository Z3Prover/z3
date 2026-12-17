module Z3.Arith.Transcendental.InverseDispatch

open Z3.Ast.Syntax
open Z3.Ast.Tags
open FStar.Real
module A = Z3.Arith.Linear.Syntax
module D = Z3.Ast.Scope
module P = Z3.Arith.Real.Power
module T = Z3ArithTranscendentals
module X = Z3.Arith.Transcendental.RewriteDispatch

#set-options "--fuel 2 --ifuel 0 --z3rlimit 10"

type operation = | Asin | Acos | Atan | Sinh | Cosh | Tanh | Asinh | Acosh | Atanh
let name (o:operation) : string =
  match o with
  | Asin -> "asin" | Acos -> "acos" | Atan -> "atan"
  | Sinh -> "sinh" | Cosh -> "cosh" | Tanh -> "tanh"
  | Asinh -> "asinh" | Acosh -> "acosh" | Atanh -> "atanh"
let tag (o:operation) : decl_kind =
  match o with
  | Asin -> 1206 | Acos -> 1207 | Atan -> 1208
  | Sinh -> 1209 | Cosh -> 1210 | Tanh -> 1211
  | Asinh -> 1212 | Acosh -> 1213 | Atanh -> 1214
let declaration (o:operation) : func_decl = {
  decl_name = name o; domain = [A.real_s]; range = A.real_s;
  interp = Some (tag o); int_params = [];
}
let operation_of (f:func_decl) : option operation =
  if f = declaration Asin then Some Asin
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
let fraction (n:int) (d:pos) : expr =
  App { decl_name = "Real"; domain = []; range = A.real_s;
        interp = Some op_num_rational; int_params = [n; d] } []
let pi_multiple (n:int) (d:pos) : expr = X.binary X.Multiply (fraction n d) X.pi_term
let negation_decl : func_decl = {
  decl_name = "-"; domain = [A.real_s]; range = A.real_s;
  interp = Some op_arith_sub; int_params = [];
}
let negate (x:expr) : expr = App negation_decl [x]
let power_decl : func_decl = {
  decl_name = "^"; domain = [A.real_s; A.real_s]; range = A.real_s;
  interp = Some op_power; int_params = [];
}
let root (x:expr) : expr = App power_decl [x; X.half]
let negative_argument (e:expr) : option expr =
  if get_sort e <> A.real_s then None
  else match e with
  | App f [x] ->
    if f = negation_decl && get_sort x = A.real_s then Some x else None
  | App f [c; x] ->
    if f = X.arithmetic_decl X.Multiply && c = X.number (-1) && get_sort x = A.real_s
    then Some x else None
  | _ -> (match A.numeral e with
          | Some (n, d) -> if n < 0 then Some (fraction (-n) d) else None
          | _ -> None)
let unit_numeral (e:expr) : bool =
  get_sort e = A.real_s &&
  (match A.numeral e with Some (n, d) -> -d <= n && n <= d | None -> false)
let strict_unit_numeral (e:expr) : bool =
  get_sort e = A.real_s &&
  (match A.numeral e with Some (n, d) -> -d < n && n < d | None -> false)
let acosh_numeral (e:expr) : bool =
  get_sort e = A.real_s &&
  (match A.numeral e with Some (n, d) -> n >= d | None -> false)

let contract (e:expr) : option expr =
  match e with
  | App f [x] ->
    if get_sort x <> A.real_s then None
    else (match operation_of f with
    | Some Asin ->
      if x = X.number 0 then Some (X.number 0)
      else if x = X.number 1 then Some (pi_multiple 1 2)
      else if x = X.number (-1) then Some (pi_multiple (-1) 2)
      else if x = fraction 1 2 then Some (pi_multiple 1 6)
      else if x = fraction (-1) 2 then Some (pi_multiple (-1) 6)
      else (match negative_argument x with Some y -> Some (negate (unary Asin y)) | _ -> None)
    | Some Acos ->
      if x = X.number 0 then Some (pi_multiple 1 2)
      else if x = X.number 1 then Some (X.number 0)
      else if x = X.number (-1) then Some X.pi_term
      else if x = fraction 1 2 then Some (pi_multiple 1 3)
      else if x = fraction (-1) 2 then Some (pi_multiple 2 3)
      else None
    | Some Atan ->
      if x = X.number 0 then Some (X.number 0)
      else if x = X.number 1 then Some (pi_multiple 1 4)
      else if x = X.number (-1) then Some (pi_multiple (-1) 4)
      else (match negative_argument x with Some y -> Some (negate (unary Atan y)) | _ -> None)
    | Some Sinh | Some Tanh ->
      if x = X.number 0 then Some (X.number 0)
      else (match operation_of f, negative_argument x with
            | Some o, Some y -> Some (negate (unary o y)) | _ -> None)
    | Some Cosh ->
      if x = X.number 0 then Some (X.number 1)
      else (match negative_argument x with Some y -> Some (unary Cosh y) | _ -> None)
    | Some Asinh | Some Atanh -> if x = X.number 0 then Some (X.number 0) else None
    | Some Acosh -> if x = X.number 1 then Some (X.number 0) else None
    | None -> None)
  | _ -> None

let composition (e:expr) : option expr =
  match e with
  | App f [App g [y]] ->
    if get_sort y <> A.real_s then None
    else if f = X.declaration X.Sin && g = declaration Asin && unit_numeral y then Some y
    else if f = X.declaration X.Cos && g = declaration Acos && unit_numeral y then Some y
    else if f = X.declaration X.Sin && g = declaration Acos && unit_numeral y
    then Some (root (X.binary X.Subtract (X.number 1) (X.binary X.Multiply y y)))
    else if f = X.declaration X.Tan && g = declaration Atan then Some y
    else if f = declaration Sinh && g = declaration Asinh then Some y
    else if f = declaration Cosh && g = declaration Acosh && acosh_numeral y then Some y
    else if f = declaration Tanh && g = declaration Atanh && strict_unit_numeral y then Some y
    else None
  | _ -> None

let root_quotient (e:expr) : option expr =
  match e with
  | App f [x; y] ->
    if f <> X.division_decl || x <> y then None
    else (match x with
      | App g [a; h] ->
        if g <> power_decl || h <> X.half || get_sort a <> A.real_s then None
        else (match A.numeral a with Some (n, _) -> if n > 0 then Some (X.number 1) else None | _ -> None)
      | _ -> None)
  | _ -> None

let sine_table (k:nat{k <= 6}) : expr =
  if k = 0 then X.number 0
  else if k = 1 then X.division (X.binary X.Subtract (root (X.number 6)) (root (X.number 2))) (X.number 4)
  else if k = 2 then X.half
  else if k = 3 then root X.half
  else if k = 4 then X.division (root (X.number 3)) (X.number 2)
  else if k = 5 then X.division (X.binary X.Add (root (X.number 6)) (root (X.number 2))) (X.number 4)
  else X.number 1
let angle_index (e:expr) : option (k:nat{k <= 6}) =
  if e = pi_multiple 0 1 then Some 0
  else if e = pi_multiple 1 12 then Some 1
  else if e = pi_multiple 1 6 then Some 2
  else if e = pi_multiple 1 4 then Some 3
  else if e = pi_multiple 1 3 then Some 4
  else if e = pi_multiple 5 12 then Some 5
  else if e = pi_multiple 1 2 then Some 6
  else None
let angle_contract (e:expr) : option expr =
  match e with
  | App f [x] ->
    (match angle_index x with
     | Some k ->
       if f = X.declaration X.Sin then Some (sine_table k)
       else if f = X.declaration X.Cos then Some (sine_table (6 - k))
       else if f = X.declaration X.Tan && k < 6
       then Some (X.division (sine_table k) (sine_table (6 - k)))
       else None
     | _ -> None)
  | _ -> None

let pi_coefficient (e:expr) : option int =
  if e = X.pi_term then Some 1
  else match e with
  | App f [n; p] ->
    if f = X.arithmetic_decl X.Multiply && p = X.pi_term && get_sort n = A.real_s then
      (match A.numeral n with Some (k, 1) -> Some k | _ -> None)
    else None
  | _ -> None
let atan_argument (e:expr) : option expr =
  match e with
  | App f [x] -> if f = declaration Atan && get_sort x = A.real_s then Some x else None
  | _ -> None
let guarded_angle (e:expr) : option (expr & expr & int) =
  match e with
  | App f [x; y] ->
    if f <> X.arithmetic_decl X.Add then None
    else (match atan_argument x, pi_coefficient y with
      | Some a, Some k -> Some (a, y, k)
      | _, _ -> (match atan_argument y, pi_coefficient x with
        | Some a, Some k -> Some (a, x, k)
        | _, _ -> None))
  | _ -> None
let negative_atan (e:expr) : bool =
  match e with
  | App f [n; x] ->
    f = X.arithmetic_decl X.Multiply && get_sort n = A.real_s &&
    A.numeral n = Some (-1, 1) && Some? (atan_argument x)
  | _ -> false
let negative_guarded_angle (e:expr) : option (expr & expr & int) =
  match e with
  | App f [x; y] ->
    if f <> X.arithmetic_decl X.Add then None
    else (match negative_atan x, pi_coefficient y with
      | true, Some k -> Some (x, y, k)
      | _, _ -> (match negative_atan y, pi_coefficient x with
        | true, Some k -> Some (y, x, k)
        | _, _ -> None))
  | _ -> None
let fractional_atan (e:expr) : bool =
  match e with
  | App f [n; x] ->
    f = X.arithmetic_decl X.Multiply && get_sort n = A.real_s &&
    (A.numeral n = Some (1, 2) || A.numeral n = Some (1, 4) ||
     A.numeral n = Some (1, 8) || A.numeral n = Some (1, 16) ||
     A.numeral n = Some (1, 32) || A.numeral n = Some (1, 64) ||
     A.numeral n = Some (1, 128) || A.numeral n = Some (1, 256) ||
     A.numeral n = Some (1, 512) || A.numeral n = Some (1, 1024) ||
     A.numeral n = Some (1, 2048) || A.numeral n = Some (1, 4096) ||
     A.numeral n = Some (1, 8192) || A.numeral n = Some (1, 16384) ||
     A.numeral n = Some (1, 32768) || A.numeral n = Some (1, 65536) ||
     A.numeral n = Some (1, 131072) || A.numeral n = Some (1, 262144) ||
     A.numeral n = Some (1, 524288) || A.numeral n = Some (1, 1048576) ||
     A.numeral n = Some (1, 2097152) || A.numeral n = Some (1, 5) ||
     A.numeral n = Some (2, 3) || A.numeral n = Some (3, 4) ||
     A.numeral n = Some (4, 5) || A.numeral n = Some (5, 6) ||
     A.numeral n = Some (6, 7) || A.numeral n = Some (7, 8) ||
     A.numeral n = Some (8, 9) || A.numeral n = Some (9, 10) ||
     A.numeral n = Some (10, 11) || A.numeral n = Some (11, 12) ||
     A.numeral n = Some (12, 13) || A.numeral n = Some (13, 14) ||
     A.numeral n = Some (14, 15)) &&
    Some? (atan_argument x)
  | _ -> false
let fractional_guarded_angle (e:expr) : option (expr & expr & int) =
  match e with
  | App f [x; y] ->
    if f <> X.arithmetic_decl X.Add then None
    else (match fractional_atan x, pi_coefficient y with
      | true, Some k -> Some (x, y, k)
      | _, _ -> (match fractional_atan y, pi_coefficient x with
        | true, Some k -> Some (y, x, k)
        | _, _ -> None))
  | _ -> None
let guarded_period (e:expr) : option expr =
  match e with
  | App f [angle] ->
    if f <> X.declaration X.Tan then None
    else (match guarded_angle angle with
      | Some (_, offset, _) -> Some (X.unary X.Tan (X.binary X.Subtract angle offset))
      | _ -> (match negative_guarded_angle angle with
        | Some (_, offset, _) -> Some (X.unary X.Tan (X.binary X.Subtract angle offset))
        | _ -> (match fractional_guarded_angle angle with
          | Some (_, offset, _) -> Some (X.unary X.Tan (X.binary X.Subtract angle offset))
          | _ -> None)))
  | _ -> None

let forward (a b:expr) : bool =
  contract a = Some b || composition a = Some b || root_quotient a = Some b ||
  angle_contract a = Some b || guarded_period a = Some b
let check (a b:expr) : bool =
  Some? (arguments_budget 128 [a; b]) &&
  D.scoped [] a && D.scoped [] b && get_sort a = A.real_s && get_sort b = A.real_s &&
  (forward a b || forward b a)

// Extend, rather than strengthen, the preceding dispatcher's interpretation.
noeq type interpretation = {
  base:X.interpretation;
  power_classifier:P.classifier;
}
let meaning (m:interpretation) (o:operation) (x:real) : GTot real =
  match o with
  | Asin -> T.asin m.base.X.basis m.base.X.principal m.base.X.outside_asin x
  | Acos -> T.acos m.base.X.basis m.base.X.principal m.base.X.outside_acos x
  | Atan -> T.atan m.base.X.basis m.base.X.principal x
  | Sinh -> T.sinh m.base.X.basis x | Cosh -> T.cosh m.base.X.basis x
  | Tanh -> T.tanh m.base.X.basis m.base.X.quotient x
  | Asinh -> T.asinh m.base.X.basis x
  | Acosh -> T.acosh m.base.X.basis m.base.X.outside_acosh x
  | Atanh -> T.atanh m.base.X.basis m.base.X.outside_atanh x
val value (m:interpretation) (e:expr) : GTot real
val lemma_contract (m:interpretation) (a b:expr)
  : Lemma (requires contract a == Some b) (ensures value m a == value m b)
val lemma_composition (m:interpretation) (a b:expr)
  : Lemma (requires composition a == Some b) (ensures value m a == value m b)
val lemma_root_quotient (m:interpretation) (a b:expr)
  : Lemma (requires root_quotient a == Some b) (ensures value m a == value m b)
val lemma_angle_contract (m:interpretation) (a b:expr)
  : Lemma (requires angle_contract a == Some b) (ensures value m a == value m b)
val lemma_guarded_period (m:interpretation) (a b:expr)
  : Lemma (requires guarded_period a == Some b) (ensures value m a == value m b)
val lemma_check (m:interpretation) (a b:expr)
  : Lemma (requires check a b) (ensures value m a == value m b)
