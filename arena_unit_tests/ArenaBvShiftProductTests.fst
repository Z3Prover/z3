module ArenaBvShiftProductTests

open Z3.Ast.Syntax
module B = Z3.Bv.Syntax
module S = Z3.Bv.ShiftProduct

let variable (w:pos) (name:string) : expr =
  App {decl_name = name; domain = []; range = B.bv_sort w; interp = None; int_params = []} []

let binary (w:pos) (op:decl_kind) (a b:expr) : expr =
  App {decl_name = "binary"; domain = [B.bv_sort w; B.bv_sort w]; range = B.bv_sort w;
       interp = Some op; int_params = [w]} [a; b]

let pair (w:pos) (swap:bool) : expr & expr =
  let x = variable w "x" in
  let y = variable w "y" in
  let count = variable w "count" in
  binary w B.op_mul (binary w B.op_shl x count) y,
  binary w B.op_shl (if swap then binary w B.op_mul y x else binary w B.op_mul x y) count

let positive_cases () : bool =
  let a, b = pair 8 true in
  let c, d = pair 1 false in
  let e, f = pair 66 true in
  S.check a b && S.check b a && S.check c d && S.check e f

let negative_cases () : bool =
  let a, b = pair 8 true in
  let x = variable 8 "x" in
  let y = variable 8 "y" in
  let count = variable 8 "count" in
  let wrong_count = binary 8 B.op_shl (binary 8 B.op_mul y x) (variable 8 "other") in
  let wrong_kind = binary 8 B.op_lshr (binary 8 B.op_mul y x) count in
  let wrong_product = binary 8 B.op_shl (binary 8 B.op_add y x) count in
  let wrong_source = binary 8 B.op_mul (binary 8 B.op_ashr x count) y in
  let lookalike = match a with App f args -> App {f with interp = None} args | _ -> a in
  not (S.check a wrong_count) && not (S.check a wrong_kind) &&
  not (S.check a wrong_product) && not (S.check wrong_source b) && not (S.check lookalike b)

let test_shift_product () : Lemma True =
  assert_norm (positive_cases ());
  assert_norm (negative_cases ())
