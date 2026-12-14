module ArenaBvBlockArithmeticTests

open Z3.Ast.Syntax
module B = Z3.Bv.Syntax
module C = Z3.Bv.BlockArithmetic

let variable (w:pos) (name:string) : expr =
  App {decl_name = name; domain = []; range = B.bv_sort w; interp = None; int_params = []} []

let binary (w:pos) (add:bool) (a b:expr) : expr =
  App {decl_name = if add then "bvadd" else "bvor";
       domain = [B.bv_sort w; B.bv_sort w]; range = B.bv_sort w;
       interp = Some (if add then B.op_add else B.op_or); int_params = [w]} [a; b]

let pair (m n:pos) (low_padding high_padding:int) (use_or:bool) : expr & expr =
  let high = variable m "h" in
  let low = variable n "l" in
  let a = B.concat m n high (B.literal n low_padding) in
  let b = B.concat m n (B.literal m high_padding) low in
  binary (m + n) true a b,
  (if use_or then binary (m + n) false b a else B.concat m n high low)

let positive_cases () : bool =
  let a, b = pair 4 4 0 0 true in
  let c, d = pair 4 4 0 0 false in
  let e, f = pair 65 1 0 0 true in
  let swapped = match a with App f [x; y] -> App f [y; x] | _ -> a in
  C.check a b && C.check b a && C.check c d && C.check e f && C.check swapped d

let negative_cases () : bool =
  let a, b = pair 4 4 1 0 true in
  let c, d = pair 4 4 0 1 true in
  let e, _ = pair 65 1 0 0 true in
  let missing_low = B.concat 65 1 (variable 65 "h") (B.literal 1 0) in
  not (C.check a b) && not (C.check c d) && not (C.check e missing_low)

let test_block_addition () : Lemma True =
  assert_norm (positive_cases ());
  assert_norm (negative_cases ())
