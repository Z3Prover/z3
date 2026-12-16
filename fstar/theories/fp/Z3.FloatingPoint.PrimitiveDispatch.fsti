module Z3.FloatingPoint.PrimitiveDispatch

open Z3.Ast.Syntax
open FStar.Real
module D = Z3.Ast.Scope
module F = Z3.FloatingPoint.RewriteDispatch
module V = Z3.FloatingPoint.Value
module E = Z3.FloatingPoint.Encoding
module C = Z3.FloatingPoint.ConversionDispatch
module R = Z3.Proof.Clause
module T = Z3.Ast.Tags
module I = Z3.FloatingPoint.IntegerDispatch

#set-options "--fuel 2 --ifuel 0 --z3rlimit 10 --smtencoding.nl_arith_repr native"

let add_decl (s:sort) : func_decl = {
  decl_name="fp.add"; domain=[F.rounding_sort;s;s]; range=s;
  interp=Some 922; int_params=[];
}
let fma_decl (s:sort) : func_decl = {
  decl_name="fp.fma"; domain=[F.rounding_sort;s;s;s]; range=s;
  interp=Some 926; int_params=[];
}
let less_decl (s:sort) : func_decl = {
  decl_name="fp.lt"; domain=[s;s]; range=bool_sort;
  interp=Some 907; int_params=[];
}
let nan_decl (s:sort) : func_decl = {
  decl_name="fp.isNaN"; domain=[s]; range=bool_sort;
  interp=Some 912; int_params=[];
}
let not_decl : func_decl = {
  decl_name="not"; domain=[bool_sort]; range=bool_sort;
  interp=Some T.op_not; int_params=[];
}
let and_decl : func_decl = {
  decl_name="and"; domain=[bool_sort;bool_sort]; range=bool_sort;
  interp=Some T.op_and; int_params=[];
}
let or_decl : func_decl = {
  decl_name="or"; domain=[bool_sort;bool_sort]; range=bool_sort;
  interp=Some T.op_or; int_params=[];
}
let infinite_decl (s:sort) : func_decl = {
  decl_name="fp.isInfinite"; domain=[s]; range=bool_sort;
  interp=Some 913; int_params=[];
}
let negative_decl (s:sort) : func_decl = {
  decl_name="fp.isNegative"; domain=[s]; range=bool_sort;
  interp=Some 917; int_params=[];
}
let ite_decl (s:sort) : func_decl = {
  decl_name="if"; domain=[bool_sort;s;s]; range=s;
  interp=Some T.op_ite; int_params=[];
}
let zero_literal (s:sort) (negative:bool) : expr =
  App {decl_name=(if negative then "-zero" else "+zero");domain=[];range=s;
       interp=Some (if negative then 904 else 903);int_params=[]} []
let nan_literal (s:sort) : expr =
  App {decl_name="NaN";domain=[];range=s;interp=Some 900;int_params=[]} []
let finite_guard (y:expr) : expr =
  App not_decl [App or_decl
    [App (nan_decl (get_sort y)) [y];App (infinite_decl (get_sort y)) [y]]]
let selected_zero (negative:bool) (y:expr) : expr =
  App (ite_decl (get_sort y))
    [App (negative_decl (get_sort y)) [y];
     zero_literal (get_sort y) (not negative);zero_literal (get_sort y) negative]
let guarded_target (negative:bool) (rm y z:expr) : expr =
  let s = get_sort y in
  App (ite_decl s)
    [finite_guard y;App (add_decl s) [rm;selected_zero negative y;z];nan_literal s]
let negative_equality (x y:expr) : expr =
  App not_decl [App (R.eq_decl (get_sort x)) [x;y]]
let literal (e:expr) : option V.value =
  match e with
  | App f [] ->
    if (f.interp = Some 900 && f.decl_name = "NaN") ||
       (f.interp = Some 901 && f.decl_name = "+oo") ||
       (f.interp = Some 902 && f.decl_name = "-oo") ||
       (f.interp = Some 903 && f.decl_name = "+zero") ||
       (f.interp = Some 904 && f.decl_name = "-zero") ||
       (f.interp = Some 950 && f.decl_name = "fp.numeral")
    then C.literal e else None
  | _ -> None
let finite_sign (e:expr) : option bool =
  match literal e with
  | Some (V.Zero n) | Some (V.Finite n _ _) -> Some n
  | _ -> None
let from_real (f:func_decl) (rm x:expr) : bool =
  f.decl_name = "to_fp" && C.opcode f [rm;x] = 953
let swapped_add (a b:expr) : bool =
  match a,b with
  | App f [rm;x;y],App g [mode;u;v] ->
    let s = get_sort x in
    F.floating_sort s && get_sort y = s && get_sort rm = F.rounding_sort &&
    f = add_decl s && g = f && mode = rm && u = y && v = x
  | _,_ -> false
let zero_fma (a b:expr) : bool =
  match a,b with
  | App f [rm;x;y;z],App g [mode;u;v] ->
    let s = get_sort x in
    F.floating_sort s && get_sort y = s && get_sort z = s &&
    get_sort rm = F.rounding_sort && f = fma_decl s && g = add_decl s && mode = rm &&
    (match literal x,finite_sign y with
     | Some (V.Zero nx),Some ny ->
       (literal u = Some (V.Zero (nx <> ny)) && get_sort u = s && v = z) ||
       (literal v = Some (V.Zero (nx <> ny)) && get_sort v = s && u = z)
     | _,_ -> false)
  | _,_ -> false
let infinity_comparison (a b:expr) : bool =
  match a,b with
  | App f [x;y],App g [left;right] ->
    let s = get_sort x in
    F.floating_sort s && get_sort y = s && f = less_decl s &&
    literal y = Some (V.Infinity false) && g = and_decl &&
    left = negative_equality x y &&
    (match right with
     | App n [App eq [u;v]] ->
       n = not_decl && eq = R.eq_decl s && u = x &&
       get_sort v = s && literal v = Some V.NaN
     | _ -> false)
  | _,_ -> false
let conversion_nan (a b:expr) : bool =
  match a with
  | App f [App g [rm;x]] ->
    f = nan_decl g.range && from_real g rm x && b = R.false_expr
  | _ -> false
let guarded_zero_fma (a b:expr) : bool =
  match a with
  | App f [rm;x;y;z] ->
    let s = get_sort y in
    F.floating_sort s && get_sort x = s && get_sort z = s &&
    get_sort rm = F.rounding_sort && f = fma_decl s &&
    (match literal x with
     | Some (V.Zero negative) -> b = guarded_target negative rm y z
     | _ -> false)
  | _ -> false
let directed (a b:expr) : bool =
  swapped_add a b || zero_fma a b || infinity_comparison a b || conversion_nan a b ||
  guarded_zero_fma a b
let check (a b:expr) : bool =
  get_sort a = get_sort b && (F.floating_sort (get_sort a) || get_sort a = bool_sort) &&
  Some? (arguments_budget 256 [a;b]) && D.scoped [] a && D.scoped [] b &&
  (directed a b || directed b a)

(* Exact unrounded points distinguish infinity, NaN and signed zero. Finite
   rounding is a free non-NaN result; no accepted rewrite is a model premise. *)
noeq type interpretation = {
  base:F.interpretation;
  real_value:expr -> GTot real;
  unrepresented:sort -> V.value -> GTot real;
  rounded:sort -> int -> real -> GTot (v:V.value{not (V.is_nan v)});
}
noeq type point =
  | PointNaN
  | PointInfinity : negative:bool -> point
  | PointFinite : amount:real -> negative:bool -> point
val number (m:interpretation) (e:expr) : GTot V.value
val truth (m:interpretation) (e:expr) : GTot bool
let equivalent (m:interpretation) (a b:expr) : prop =
  if get_sort a = bool_sort then truth m a == truth m b
  else number m a == number m b
val lemma_check (m:interpretation) (a b:expr)
  : Lemma (requires check a b) (ensures equivalent m a b)

let exact_one : expr =
  App {decl_name="fp.numeral";domain=[];range=I.format;interp=Some 950;int_params=[24]} []
let exact_target (y:expr) : expr =
  App (ite_decl I.format) [finite_guard y;exact_one;nan_literal I.format]
let exact_directed (a b:expr) : bool =
  match a with
  | App f [rm;x;y;z] ->
    f = fma_decl I.format && get_sort y = I.format && z = exact_one &&
    Some? (I.mode rm) &&
    (x = zero_literal I.format false || x = zero_literal I.format true) &&
    b = exact_target y
  | _ -> false
let exact_check (a b:expr) : bool =
  get_sort a = I.format && get_sort b = I.format &&
  Some? (arguments_budget 256 [a;b]) && D.scoped [] a && D.scoped [] b &&
  (exact_directed a b || exact_directed b a)

(* A separate IEEE-exact profile fixes rounding only at representable +1 in
   format3/4 and valid modes. The original free-rounding interpretation is unchanged. *)
val exact_number (m:interpretation) (e:expr) : GTot V.value
let exact_equivalent (m:interpretation) (a b:expr) : prop =
  exact_number m a == exact_number m b
val lemma_exact_check (m:interpretation) (a b:expr)
  : Lemma (requires exact_check a b) (ensures exact_equivalent m a b)
