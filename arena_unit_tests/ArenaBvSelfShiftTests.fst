module ArenaBvSelfShiftTests

open Z3.Ast.Syntax
module B = Z3.Bv.Syntax
module S = Z3.Bv.SelfShift

let variable (w:pos) (name:string) : expr =
  App {decl_name = name; domain = []; range = B.bv_sort w; interp = None; int_params = []} []

let pair (w:pos) (self:bool) (op:decl_kind) : expr & expr =
  let a = variable w "a" in
  let amount = if self then a else variable w "b" in
  App {decl_name = "bvlshr"; domain = [B.bv_sort w; B.bv_sort w]; range = B.bv_sort w;
       interp = Some op; int_params = [w]} [a; amount], B.literal w 0

let positive_cases () : bool =
  let a, b = pair 8 true B.op_lshr in
  let c, d = pair 1 true B.op_lshr in
  let e, f = pair 66 true B.op_lshr in
  S.check a b && S.check b a && S.check c d && S.check e f

let negative_cases () : bool =
  let a, b = pair 8 false B.op_lshr in
  let c, d = pair 8 true B.op_shl in
  let e, f = pair 8 true B.op_ashr in
  let g, _ = pair 66 true B.op_lshr in
  let h, i = pair 4097 true B.op_lshr in
  let j, k = pair 8 true B.op_lshr in
  let lookalike = match j with App f args -> App {f with interp = None} args | _ -> j in
  not (S.check a b) && not (S.check c d) && not (S.check e f) &&
  not (S.check g (B.literal 66 1)) && not (S.check h i) && not (S.check lookalike k)

let test_self_shift () : Lemma True =
  assert_norm (positive_cases ());
  assert_norm (negative_cases ())
