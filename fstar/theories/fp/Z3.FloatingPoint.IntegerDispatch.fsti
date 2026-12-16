module Z3.FloatingPoint.IntegerDispatch

open Z3.Ast.Syntax
module A = Z3.Arith.Linear.Syntax
module D = Z3.Ast.Scope
module F = Z3.FloatingPoint.RewriteDispatch
module V = Z3.FloatingPoint.Value
module R = Z3.Proof.Clause
module T = Z3.Ast.Tags

#set-options "--fuel 2 --ifuel 0 --z3rlimit 10"

let format : sort = SortApp (FloatSymbol 3 4) []
let mode_expr (n:nat) : expr =
  let name = if n = 0 then "roundNearestTiesToEven"
             else if n = 1 then "roundNearestTiesToAway"
             else if n = 2 then "roundTowardPositive"
             else if n = 3 then "roundTowardNegative" else "roundTowardZero" in
  App {decl_name=name;domain=[];range=F.rounding_sort;interp=Some 921;int_params=[n]} []
let mode (e:expr) : option nat =
  match F.rounding_literal e with
  | Some n -> if e = mode_expr n then Some n else None
  | _ -> None
let to_real_decl : func_decl = {
  decl_name="to_real";domain=[A.int_s];range=A.real_s;interp=Some 31;int_params=[];
}
let cast_decl : func_decl = {
  decl_name="to_fp";domain=[F.rounding_sort;A.real_s];range=format;
  interp=Some 953;int_params=[3;4];
}
let cast (rm:nat) (x:expr) : expr =
  App cast_decl [mode_expr rm;App to_real_decl [x]]
let integer_cast (e:expr) : option (nat & expr) =
  match e with
  | App f [rm;App g [x]] ->
    if f = cast_decl && g = to_real_decl && get_sort x = A.int_s then
      (match mode rm with Some n -> Some (n,x) | _ -> None)
    else None
  | _ -> None
let predicate_decl (op:nat) : func_decl = {
  decl_name=(if op = 913 then "fp.isInfinite" else "fp.isNormal");
  domain=[format];range=bool_sort;interp=Some op;int_params=[];
}
let numeral (n:int) : expr =
  App {decl_name="Int";domain=[];range=A.int_s;interp=Some 22;int_params=[n;1]} []
let comparison_decl (upper:bool) : func_decl = {
  decl_name=(if upper then ">=" else "<=");domain=[A.int_s;A.int_s];
  range=bool_sort;interp=Some (if upper then 29 else 27);int_params=[];
}
let boolean_decl (op:nat) : func_decl = {
  decl_name=(if op = T.op_not then "not" else if op = T.op_or then "or" else "and");
  domain=(if op = T.op_not then [bool_sort] else [bool_sort;bool_sort]);
  range=bool_sort;interp=Some op;int_params=[];
}
let negate (e:expr) = App (boolean_decl T.op_not) [e]
let upper (x:expr) = App (comparison_decl true) [x;numeral 16]
let lower (x:expr) = App (comparison_decl false) [x;numeral (-16)]
let overflow (rm:nat) (x:expr) : expr =
  if rm <= 1 then App (boolean_decl T.op_or) [upper x;lower x]
  else if rm = 2 then upper x else if rm = 3 then lower x else R.false_expr
let normal (rm:nat) (x:expr) : expr =
  App (boolean_decl T.op_and)
    [negate (App (R.eq_decl A.int_s) [x;numeral 0]);negate (overflow rm x)]
let rewrite (a:expr) : option expr =
  match a with
  | App f [x] ->
    (match integer_cast x with
     | Some (rm,i) ->
       if f = predicate_decl 913 then Some (overflow rm i)
       else if f = predicate_decl 915 then Some (normal rm i) else None
     | _ -> None)
  | _ -> None
let check (a b:expr) : bool =
  get_sort a = bool_sort && get_sort b = bool_sort &&
  Some? (arguments_budget 128 [a;b]) && D.scoped [] a && D.scoped [] b &&
  (rewrite a = Some b || rewrite b = Some a)

(* All nonzero integers through15 are exactly representable. Beyond them,
   directed rounding either saturates at rank55 or produces signed infinity. *)
let integer_rank (n:pos) : pos =
  if n >= 8 then 40 + n else if n >= 4 then 32 + 2*n
  else if n >= 2 then 24 + 4*n else 24
let round_integer (rm:nat) (n:int) : V.value =
  if n = 0 then V.Zero false
  else
    let negative = n < 0 in
    let magnitude = if negative then -n else n in
    if magnitude <= 15 then V.Finite negative (integer_rank magnitude) true
    else if rm <= 1 || (if negative then rm = 3 else rm = 2) then V.Infinity negative
    else V.Finite negative 55 true

noeq type interpretation = {
  integer_atom:expr -> GTot int;
  floating_atom:expr -> GTot V.value;
  boolean_atom:expr -> GTot bool;
}
val integer (m:interpretation) (e:expr) : GTot int
val number (m:interpretation) (e:expr) : GTot V.value
val truth (m:interpretation) (e:expr) : GTot bool
val lemma_check (m:interpretation) (a b:expr)
  : Lemma (requires check a b) (ensures truth m a == truth m b)
