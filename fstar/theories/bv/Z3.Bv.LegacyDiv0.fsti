module Z3.Bv.LegacyDiv0

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

open Z3.Ast.Syntax
module B = Z3.Bv.Syntax
module D = Z3.Ast.Scope
module R = Z3.Proof.Clause
module S = Z3.Bv.Signed

(* This profile is deliberately restricted to the native eight-bit fixtures.
   The standard SMT-LIB division model and checker remain unchanged. *)
type word = n:int{0 <= n /\ n < 256}
type external0 = op:int -> value:int -> GTot word
let sort8 = B.bv_sort 8
let literal (n:int) = B.literal 8 n

let binary_decl (op:int) : func_decl = {
  decl_name = if op = 109 then "bvudiv" else if op = 110 then "bvurem"
              else if op = 159 then "bvudiv_i" else if op = 160 then "bvurem_i"
              else if op = 137 then "bvsmod"
              else "bvadd";
  domain = [sort8; sort8]; range = sort8; interp = Some op; int_params = [8];
}
let application (op:int) (a b:expr) : expr = App (binary_decl op) [a; b]
let zero_decl (op:int) : func_decl = {
  decl_name = if op = 109 then "bvudiv0" else if op = 137 then "bvsmod0" else "bvurem0";
  domain = [sort8]; range = sort8; interp = Some (if op = 137 then 168 else op + 55); int_params = [8];
}
let zero_application (op:int) (a:expr) : expr = App (zero_decl op) [a]
let choice (c a b:expr) : expr = App (B.term_ite_decl sort8) [c; a; b]

let binary (e:expr) : option (int & expr & expr) =
  match e with
  | App f [a; b] ->
    (match f.interp with
     | Some op ->
       if (op = 109 || op = 110 || op = 137 || op = 159 || op = 160 || op = 104) &&
          f = binary_decl op && get_sort a = sort8 && get_sort b = sort8
       then Some (op, a, b) else None
     | None -> None)
  | _ -> None

let unary (e:expr) : option (int & expr) =
  match e with
  | App f [a] ->
    (match f.interp with
     | Some tag ->
       let op = if tag = 168 then 137 else tag - 55 in
       if (op = 109 || op = 110 || op = 137) && f = zero_decl op && get_sort a = sort8
       then Some (op, a) else None
     | None -> None)
  | _ -> None

let expansion (e:expr) : option expr =
  match binary e with
  | Some (op, a, b) ->
    if op = 109 || op = 110 then
      Some (if B.numeral b = Some (8, 0) then zero_application op a
            else choice (R.mk_eq_expr b (literal 0)) (zero_application op a)
                 (application (op + 50) a b))
    else if op = 160 && B.numeral a = Some (8, 0) then Some (literal 0)
    else None
  | None -> None

let predecessor (e:expr) : option expr =
  match binary e with
  | Some (110, a, b) ->
    if a = application 104 (literal 255) b then
      Some (choice (R.mk_eq_expr b (literal 0)) (zero_application 110 (literal 255)) a)
    else None
  | _ -> None

let zero_dividend (e:expr) : option expr =
  match binary e with
  | Some (op, a, b) ->
    if (op = 110 || op = 137) && B.numeral a = Some (8, 0) then
      Some (choice (R.mk_eq_expr b (literal 0)) (zero_application op a)
        (if op = 137 then application 110 a b else literal 0))
    else None
  | _ -> None

let absorb_choice (e:expr) : option expr =
  match e with
  | App f [c; a; App g [d; b; z]] ->
    if f = B.term_ite_decl sort8 && g = f && c = d
    then Some (choice c a z) else None
  | _ -> None

let check (a b:expr) : bool =
  Some? (expression_budget 256 a) && Some? (expression_budget 256 b) &&
  D.scoped [] a && D.scoped [] b && get_sort a = sort8 && get_sort b = sort8 &&
  (expansion a = Some b || expansion b = Some a ||
   predecessor a = Some b || predecessor b = Some a ||
   zero_dividend a = Some b || zero_dividend b = Some a ||
   absorb_choice a = Some b || absorb_choice b = Some a)

let internal (op:int) (x y:word) : GTot word =
  if op = 137 then S.division 8 B.op_smod x y % 256
  else if op = 109 || op = 159 then (if y = 0 then 255 else x / y)
  else if y = 0 then x else x % y

let primitive (external:external0) (op:int) (x y:word) : GTot word =
  if op = 104 then (x + y) % 256
  else if (op = 109 || op = 110 || op = 137) && y = 0 then external op x
  else internal op x y

(* These are primitive operation meanings, not rewrite assumptions.
   In particular no relation is imposed between different zero-functions. *)
let model (number:expr -> GTot word) (truth:expr -> GTot bool) (external:external0) : prop =
  (forall (e:expr) (n:int). B.numeral e == Some (8, n) ==> number e == n) /\
  (forall (e:expr) (op:int) (a b:expr). binary e == Some (op, a, b) ==>
    number e == primitive external op (number a) (number b)) /\
  (forall (e:expr) (op:int) (a:expr). unary e == Some (op, a) ==>
    number e == external op (number a)) /\
  (forall (a b:expr). get_sort a == sort8 /\ get_sort b == sort8 ==>
    truth (R.mk_eq_expr a b) == (number a = number b)) /\
  (forall (c a b:expr). number (choice c a b) == (if truth c then number a else number b))

val lemma_check (number:expr -> GTot word) (truth:expr -> GTot bool)
  (external:external0) (a b:expr)
  : Lemma (requires model number truth external /\ check a b)
          (ensures number a == number b)

val number (external:external0) (e:expr) : GTot word
val truth (external:external0) (e:expr) : GTot bool
val lemma_model (external:external0)
  : Lemma (model (number external) (truth external) external)
