module ArenaBvPowerContextTests

open Z3.Ast.Syntax
module B = Z3.Bv.Syntax
module C = Z3.Bv.PowerContext

let variable (w:pos) : expr =
  App {decl_name = "a"; domain = []; range = B.bv_sort w; interp = None; int_params = []} []

let binary (w:pos) (op:decl_kind) (name:string) (a b:expr) : expr =
  App {decl_name = name; domain = [B.bv_sort w; B.bv_sort w]; range = B.bv_sort w;
       interp = Some op; int_params = [w]} [a; b]

let pair (w:pos) (coefficient mask:int) (swapped:bool) : expr & expr =
  let product = binary w B.op_mul "bvmul" (B.literal w coefficient) (variable w) in
  let m = B.literal w mask in
  (if swapped then binary w B.op_and "bvand" m product
   else binary w B.op_and "bvand" product m), B.literal w 0

let positive_cases () : bool =
  let a, b = pair 8 4 3 false in
  let c, d = pair 8 4 3 true in
  let e, f = pair 66 (pow2 65) (pow2 65 - 1) false in
  C.check a b && C.check b a && C.check c d && C.check e f

let negative_cases () : bool =
  let a, b = pair 8 4 7 false in
  let c, d = pair 8 2 3 false in
  let e, f = pair 66 (pow2 65) (pow2 66 - 1) false in
  let source, zero = pair 8 4 3 false in
  let opaque_source = match source with App f args -> App {f with interp = None} args | _ -> source in
  not (C.check a b) && not (C.check c d) && not (C.check e f) && not (C.check opaque_source zero)

let test_low_product_mask () : Lemma True =
  assert_norm (positive_cases ());
  assert_norm (negative_cases ())
