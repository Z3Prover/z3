module Z3.Arith.Real.AlgebraicDispatch

open Z3.Ast.Syntax
open FStar.Real
module A = Z3.Arith.Linear.Syntax
module D = Z3.Ast.Scope
module P = Z3.Arith.Real.Power
module R = Z3.Proof.Clause

#set-options "--fuel 2 --ifuel 0 --z3rlimit 10 --smtencoding.nl_arith_repr native"

type ratio = int & pos
let scalar (q:ratio) : real = let n,d = q in of_int n /. of_int d
let product (q r:ratio) : ratio =
  let n,d = q in let k,e = r in (n*k,d*e)
let same (q r:ratio) : bool =
  let n,d = q in let k,e = r in n*e = k*d
let larger (q r:ratio) : bool =
  let n,d = q in let k,e = r in n*e > k*d
let positive (q:ratio) : bool = let n,_ = q in n > 0

let fraction (n:int) (d:pos) : expr =
  App { decl_name="Real"; domain=[]; range=A.real_s;
        interp=Some 22; int_params=[n;d] } []
let numeral (e:expr) : option ratio =
  match e with
  | App f [] ->
    (match f.int_params with
     | [n;d] ->
       if 0 < d && d <= 18446744073709551616 &&
          -18446744073709551616 <= n && n <= 18446744073709551616 &&
          e = fraction n d then Some (n,d) else None
     | _ -> None)
  | _ -> None
let binary_decl (name:string) (op:nat) (result:sort) : func_decl = {
  decl_name=name; domain=[A.real_s;A.real_s]; range=result;
  interp=Some op; int_params=[];
}
let times = binary_decl "*" 24 A.real_s
let divide = binary_decl "/" 26 A.real_s
let power = binary_decl "^" 40 A.real_s
let le = binary_decl "<=" 27 bool_sort
let root (x:expr) : expr = App power [x;fraction 1 2]
let root_ratio (e:expr) : option ratio =
  match e with
  | App f [x;h] ->
    if f = power && h = fraction 1 2 then
      (match numeral x with Some q -> if positive q then Some q else None | _ -> None)
    else None
  | _ -> None

let directed (a b:expr) : bool =
  match a with
  | App f [x;y] ->
    if f = times then
      (match root_ratio x,numeral b with
       | Some q,Some r -> x = y && same q r
       | _,_ -> false)
    else if f = power then
      (match root_ratio x,numeral y,numeral b with
       | Some q,Some exponent,Some r -> same exponent (2,1) && same q r
       | _,_,_ -> false)
    else if f = divide then
      (match root_ratio x,numeral y,root_ratio b with
       | Some q,Some k,Some r -> positive k && same q (product (product r k) k)
       | _,_,_ ->
         (match numeral x,root_ratio y with
          | Some q,Some r -> b = y && same q r
          | _,_ ->
            (match root_ratio x,root_ratio y,numeral b with
             | Some q,Some r,Some k -> positive k && same q (product r (product k k))
             | _,_,_ -> false)))
    else if f = le then
      (match numeral x,root_ratio y with
       | Some q,Some r -> positive q && larger (product q q) r && b = R.false_expr
       | _,_ -> false)
    else false
  | _ -> false
let check (a b:expr) : bool =
  get_sort a = get_sort b && (get_sort a = A.real_s || get_sort a = bool_sort) &&
  Some? (arguments_budget 128 [a;b]) && D.scoped [] a && D.scoped [] b &&
  (directed a b || directed b a)

noeq type interpretation = {
  classifier:P.classifier;
  atom:expr -> GTot real;
  boolean:expr -> GTot bool;
  division_zero:real -> GTot real;
}
val value (m:interpretation) (e:expr) : GTot real
val truth (m:interpretation) (e:expr) : GTot bool
let equivalent (m:interpretation) (a b:expr) : prop =
  if get_sort a = bool_sort then truth m a == truth m b
  else value m a == value m b
val lemma_check (m:interpretation) (a b:expr)
  : Lemma (requires check a b) (ensures equivalent m a b)
