module ArenaBvShiftComposeTests

open Z3.Ast.Syntax
module B = Z3.Bv.Syntax
module S = Z3.Bv.ShiftCompose

let variable (w:pos) (name:string) : expr =
  App {decl_name = name; domain = []; range = B.bv_sort w; interp = None; int_params = []} []

let binary (w:pos) (op:decl_kind) (a b:expr) : expr =
  App {decl_name = "binary"; domain = [B.bv_sort w; B.bv_sort w]; range = B.bv_sort w;
       interp = Some op; int_params = [w]} [a; b]

let pair (w:pos) (connector:decl_kind) (reverse:bool) (otherwise:int) : expr & expr =
  let x = variable w "x" in
  let a = variable w "a" in
  let b = variable w "b" in
  let sum = binary w connector a b in
  let guard = if reverse then B.unsigned w B.op_ule sum a else B.unsigned w B.op_ule a sum in
  binary w B.op_shl (binary w B.op_shl x a) b,
  App (B.term_ite_decl (B.bv_sort w)) [guard; binary w B.op_shl x sum; B.literal w otherwise]

let positive_cases () : bool =
  let a, b = pair 8 B.op_add false 0 in
  let c, d = pair 1 B.op_add false 0 in
  let e, f = pair 66 B.op_add false 0 in
  S.check a b && S.check b a && S.check c d && S.check e f

let negative_cases () : bool =
  let a, b = pair 8 B.op_or false 0 in
  let c, d = pair 8 B.op_add true 0 in
  let e, f = pair 66 B.op_add false 1 in
  let g, h = pair 8 B.op_add false 0 in
  let no_guard = match h with App _ [_; shifted; _] -> shifted | _ -> h in
  let lookalike = match h with App decl args -> App {decl with interp = None} args | _ -> h in
  not (S.check a b) && not (S.check c d) && not (S.check e f) &&
  not (S.check g no_guard) && not (S.check g lookalike)

let test_shift_compose () : Lemma True =
  assert_norm (positive_cases ());
  assert_norm (negative_cases ())
