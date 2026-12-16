module Z3.Arith.NaryDivisionDispatch

open Z3.Ast.Syntax
open Z3.Ast.Tags
module L = FStar.List.Tot
module D = Z3.Ast.Scope
module N = Z3.Arith.NaryDivision

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

type carrier = | Integer | Real
let carrier_sort (c:carrier) : sort =
  SortApp (if c = Integer then IntSymbol else RealSymbol) []
let rec domains (s:sort) (n:nat) : Tot (list sort) (decreases n) =
  if n = 0 then [] else s :: domains s (n - 1)
let declaration (c:carrier) (n:nat) : func_decl = {
  decl_name = (if c = Integer then "div" else "/");
  domain = domains (carrier_sort c) n; range = carrier_sort c;
  interp = Some (if c = Integer then op_idiv else op_arith_div); int_params = [];
}
let operation_of (f:func_decl) (n:nat) : option carrier =
  if f = declaration Integer n then Some Integer
  else if f = declaration Real n then Some Real
  else None
let rec same_sort (s:sort) (args:list expr) : Tot bool (decreases args) =
  match args with
  | [] -> true
  | x :: rest -> get_sort x = s && same_sort s rest
let rec lower (c:carrier) (first:expr) (rest:list expr)
  : Tot expr (decreases rest) =
  match rest with
  | [] -> first
  | x :: tail -> lower c (App (declaration c 2) [first; x]) tail
let candidate (e:expr) : option expr =
  match e with
  | App f (x :: y :: z :: tail) ->
    let args = x :: y :: z :: tail in
    if L.length args > 32 then None
    else (match operation_of f (L.length args) with
          | Some c -> if same_sort (carrier_sort c) args
                      then Some (lower c x (y :: z :: tail)) else None
          | None -> None)
  | _ -> None
let one_way (a b:expr) : bool =
  match candidate a with Some target -> target = b | None -> false
let check (a b:expr) : bool =
  match expression_budget 128 a with
  | None -> false
  | Some remaining ->
    Some? (expression_budget remaining b) &&
    D.scoped [] a && D.scoped [] b && (one_way a b || one_way b a)

(* A free binary algebra preserves every argument-dependent zero choice. *)
noeq type interpretation (a:Type0) = {
  divide: carrier -> a -> a -> GTot a;
  atom: expr -> GTot a;
}
let rec value (#a:Type0) (m:interpretation a) (e:expr)
  : GTot a (decreases e) =
  match e with
  | App f (x :: y :: rest) ->
    (match operation_of f (L.length (x :: y :: rest)) with
     | Some c -> N.left_fold (m.divide c) (value m x) (values m (y :: rest))
     | None -> m.atom e)
  | _ -> m.atom e
and values (#a:Type0) (m:interpretation a) (es:list expr)
  : GTot (list a) (decreases es) =
  match es with
  | [] -> []
  | x :: rest -> value m x :: values m rest

val lemma_lower (#a:Type0) (m:interpretation a) (c:carrier) (first:expr) (rest:list expr)
  : Lemma (value m (lower c first rest) ==
           N.left_fold (m.divide c) (value m first) (values m rest))

val lemma_check (#a:Type0) (m:interpretation a) (left right:expr)
  : Lemma (requires check left right)
          (ensures value m left == value m right)
