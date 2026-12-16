module Z3.Arith.Integer.IndexedBitwise

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

open Z3.Ast.Syntax
module D = Z3.Ast.Scope
module N = Z3.Proof.DistinctRewrite
module U = FStar.UInt
let int_sort = SortApp IntSymbol []

let name (op:int) : string =
  if op = 41 then "band" else if op = 42 then "shl"
  else if op = 43 then "lshr" else "ashr"

let classify (f:func_decl) : option (pos & int) =
  match f.int_params, f.interp with
  | [w], Some op ->
    if w > 0 && w <= 64 && op >= 41 && op <= 44 &&
       f.decl_name = name op && f.domain = [int_sort; int_sort] &&
       f.range = int_sort then Some (w, op) else None
  | _ -> None

let value (w:pos) (op:int) (x y:int) : int =
  let a = U.to_uint_t w x in
  let b = U.to_uint_t w y in
  if op = 41 then U.logand a b
  else if op = 42 then
    (if b >= w then 0 else (a * pow2 b) % pow2 w)
  else if op = 43 then
    (if b >= w then 0 else a / pow2 b)
  else if a < pow2 (w - 1) then
    (if b >= w then 0 else a / pow2 b)
  else if b >= w then pow2 w - 1
  else a / pow2 b + pow2 w - pow2 (w - b)

let result (e:expr) : option int =
  match e with
  | App f [a; b] ->
    (match classify f with
     | Some (w, op) ->
       (match N.integer a, N.integer b with
        | Some x, Some y -> Some (value w op x y)
        | Some 0, _ -> Some 0
        | _, Some 0 -> if op = 41 then Some 0 else None
        | _ -> None)
     | None -> None)
  | _ -> None

let check (a b:expr) : bool =
  Some? (expression_budget 128 a) && Some? (expression_budget 128 b) &&
  D.scoped [] a && D.scoped [] b && get_sort a = int_sort && get_sort b = int_sort &&
  ((Some? (result a) && result a = N.integer b) ||
   (Some? (result b) && result b = N.integer a))

let model (number:expr -> GTot int) : prop =
  (forall (e:expr) (n:int). N.integer e == Some n ==> number e == n) /\
  (forall (f:func_decl) (a b:expr) (w:pos) (op:int).
    classify f == Some (w, op) ==>
    number (App f [a; b]) == value w op (number a) (number b))

val lemma_left_zero (w:pos) (op:int) (y:int)
  : Lemma (requires 41 <= op /\ op <= 44) (ensures value w op 0 y == 0)

val lemma_right_zero (w:pos) (x:int)
  : Lemma (value w 41 x 0 == 0)

val lemma_check (number:expr -> GTot int) (a b:expr)
  : Lemma (requires model number /\ check a b) (ensures number a == number b)

val evaluate (e:expr) : GTot int
val lemma_model () : Lemma (model evaluate)
