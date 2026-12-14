module ArenaBvPowerOfTwoTests

open Z3.Ast.Syntax
module B = Z3.Bv.Syntax
module P = Z3.Bv.PowerOfTwo

let variable (w:pos) : expr =
  App {decl_name = "a"; domain = []; range = B.bv_sort w; interp = None; int_params = []} []

let binary (w:pos) (divide:bool) (a b:expr) : expr =
  App {decl_name = if divide then "bvudiv" else "bvmul";
       domain = [B.bv_sort w; B.bv_sort w]; range = B.bv_sort w;
       interp = Some (if divide then B.op_udiv else B.op_mul); int_params = [w]} [a; b]

let multiplication_pair (coefficient:int) : expr & expr =
  let a = variable 8 in
  binary 8 false (B.literal 8 coefficient) a,
  B.concat 5 3 (B.order_slice 8 4 0 a) (B.literal 3 0)

let division_pair (divisor:int) : expr & expr =
  let a = variable 8 in
  binary 8 true a (B.literal 8 divisor),
  B.concat 3 5 (B.literal 3 0) (B.order_slice 8 7 3 a)

let wide_pair (divide:bool) (coefficient:int) : expr & expr =
  let a = variable 66 in
  let c = B.literal 66 coefficient in
  if divide then
    binary 66 true a c,
    B.concat 65 1 (B.literal 65 0) (B.order_slice 66 65 65 a)
  else
    binary 66 false c a,
    B.concat 1 65 (B.order_slice 66 0 0 a) (B.literal 65 0)

let remainder_pair (w:pos) (divisor mask:int) : expr & expr =
  let a = variable w in
  App {decl_name = "bvurem"; domain = [B.bv_sort w; B.bv_sort w]; range = B.bv_sort w;
       interp = Some B.op_urem; int_params = [w]} [a; B.literal w divisor],
  App {decl_name = "bvand"; domain = [B.bv_sort w; B.bv_sort w]; range = B.bv_sort w;
       interp = Some B.op_and; int_params = [w]} [a; B.literal w mask]

let positive_cases () : bool =
  let a, b = multiplication_pair 8 in
  let c, d = division_pair 8 in
  let e, f = wide_pair false (pow2 65) in
  let g, h = wide_pair true (pow2 65) in
  let i, j = remainder_pair 8 8 7 in
  let k, l = remainder_pair 66 (pow2 65) (pow2 65 - 1) in
  P.check a b && P.check b a && P.check c d && P.check e f && P.check g h &&
  P.check i j && P.check k l &&
  P.check (binary 8 false (variable 8) (B.literal 8 8)) b

let negative_cases () : bool =
  let a, b = multiplication_pair 6 in
  let c, d = division_pair 0 in
  let e, f = wide_pair false (pow2 64) in
  let g, h = wide_pair true (pow2 64) in
  let source, _ = multiplication_pair 8 in
  let wrong_slice = B.concat 5 3 (B.order_slice 8 5 1 (variable 8)) (B.literal 3 0) in
  let opaque_source = match source with App f args -> App {f with interp = None} args | _ -> source in
  let i, j = remainder_pair 8 8 15 in
  let k, l = remainder_pair 66 (pow2 65) (pow2 64 - 1) in
  not (P.check a b) && not (P.check c d) && not (P.check e f) && not (P.check g h) &&
  not (P.check source wrong_slice) && not (P.check opaque_source b) &&
  not (P.check i j) && not (P.check k l)

let test_power_bridges () : Lemma True =
  assert_norm (positive_cases ());
  assert_norm (negative_cases ())
