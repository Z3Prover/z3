module ArenaBvOffsetOrderTests

open Z3.Ast.Syntax
module B = Z3.Bv.Syntax
module O = Z3.Bv.OffsetOrder
module L = FStar.List.Tot
module R = Z3.Proof.Clause

let variable (w:pos) (name:string) : expr =
  App {decl_name = name; domain = []; range = B.bv_sort w; interp = None; int_params = []} []

let add (w:pos) (args:list expr) : expr =
  App {decl_name = "bvadd"; domain = L.map (fun _ -> B.bv_sort w) args;
       range = B.bv_sort w; interp = Some B.op_add; int_params = [w]} args

let bound_pair (w:pos) (n:int) : expr & expr =
  let x = variable w "x" in
  B.unsigned w B.op_ule (B.literal w n) (add w [B.literal w n; x]),
  B.unsigned w B.op_ule x (B.literal w (pow2 w - 1 - n))

let difference_pair (w:pos) (lo hi:int) (tail:list expr) : expr & expr =
  let left = add w (B.literal w lo :: tail) in
  let right = add w (B.literal w hi :: tail) in
  B.unsigned w B.op_ule left right,
  B.unsigned w B.op_ule (B.literal w (hi - lo)) right

let interval_pair (w:pos) (lo hi:int) (tail:list expr) : expr & expr =
  let left = add w (B.literal w lo :: tail) in
  let right = add w (B.literal w hi :: tail) in
  let sum = match tail with [x] -> x | _ -> add w tail in
  let lower = B.unsigned w B.op_ule (B.literal w (pow2 w - lo)) sum in
  let upper = B.unsigned w B.op_ule sum (B.literal w (pow2 w - hi - 1)) in
  B.unsigned w B.op_ule left right, App (R.and_decl [lower; upper]) [lower; upper]

let positive_cases () : bool =
  let a, b = bound_pair 8 5 in
  let c, d = bound_pair 1 1 in
  let e, f = bound_pair 66 5 in
  let x = variable 8 "x" in
  let y = variable 8 "y" in
  let g, h = difference_pair 8 2 5 [x; y] in
  let i, j = difference_pair 8 5 5 [x] in
  let k, l = interval_pair 8 5 2 [x; y] in
  let m, n = interval_pair 1 1 0 [variable 1 "x"] in
  let p, q = interval_pair 66 5 2 [variable 66 "x"; variable 66 "y"] in
  O.check a b && O.check b a && O.check c d && O.check e f &&
  O.check g h && O.check h g && O.check i j && O.check k l && O.check l k &&
  O.check m n && O.check p q

let negative_cases () : bool =
  let x = variable 8 "x" in
  let y = variable 8 "y" in
  let z = variable 8 "z" in
  let a, b = bound_pair 8 5 in
  let wrong_bound = B.unsigned 8 B.op_ule x (B.literal 8 249) in
  let strict = B.unsigned 8 B.op_ult (B.literal 8 5) (add 8 [B.literal 8 5; x]) in
  let g, h = difference_pair 8 2 5 [x; y] in
  let changed_tail = B.unsigned 8 B.op_ule
    (add 8 [B.literal 8 2; x; z]) (add 8 [B.literal 8 5; x; y]) in
  let wrong_difference = B.unsigned 8 B.op_ule (B.literal 8 4) (add 8 [B.literal 8 5; x; y]) in
  let k, l = interval_pair 8 5 2 [x; y] in
  let sum = add 8 [x; y] in
  let lower = B.unsigned 8 B.op_ule (B.literal 8 251) sum in
  let wrong_upper = B.unsigned 8 B.op_ule sum (B.literal 8 254) in
  let wrong_interval = App (R.and_decl [lower; wrong_upper]) [lower; wrong_upper] in
  let lookalike = match l with App decl args -> App {decl with interp = None} args | _ -> l in
  let v, w = bound_pair 4097 5 in
  not (O.check a wrong_bound) && not (O.check strict b) &&
  not (O.check changed_tail h) && not (O.check g wrong_difference) &&
  not (O.check k wrong_interval) && not (O.check k lookalike) && not (O.check v w)

let test_offset_order () : Lemma True =
  assert_norm (positive_cases ());
  assert_norm (negative_cases ())
