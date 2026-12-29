module Z3.Arith.Linear.SyntaxTests

module A = Z3.Arith.Linear.Syntax

open Z3.Ast.Syntax
open Z3.Ast.Tags

let identity_decl (s:sort) (name:string) (tag:decl_kind) : func_decl =
  { decl_name = name; domain = [s]; range = s; interp = Some tag; int_params = [] }

let unary_int_div = identity_decl A.int_s "div" op_idiv

let test_native_unary_identities () : Lemma True =
  assert_norm (A.operation_of (identity_decl A.int_s "div" op_idiv) [Var 0 A.int_s] = Some A.Add);
  assert_norm (A.operation_of (identity_decl A.real_s "/" op_arith_div) [Var 0 A.real_s] = Some A.Add);
  assert_norm (A.operation_of (identity_decl A.real_s "to_real" op_to_real) [Var 0 A.real_s] = Some A.Add);
  assert_norm (A.operation_of (identity_decl A.int_s "to_int" op_to_int) [Var 0 A.int_s] = Some A.Add)

let test_native_unary_identity_boundaries () : Lemma True =
  assert_norm (A.operation_of { unary_int_div with int_params = [1] } [Var 0 A.int_s] = None);
  assert_norm (A.operation_of { unary_int_div with interp = None } [Var 0 A.int_s] = None);
  assert_norm (A.operation_of { unary_int_div with decl_name = "/" } [Var 0 A.int_s] = None);
  assert_norm (A.operation_of unary_int_div [] = None);
  assert_norm (A.operation_of unary_int_div [Var 0 A.int_s; Var 1 A.int_s] = None);
  assert_norm (A.operation_of (identity_decl A.real_s "div" op_idiv) [Var 0 A.real_s] = None);
  assert_norm (A.operation_of (identity_decl A.int_s "/" op_arith_div) [Var 0 A.int_s] = None);
  assert_norm (A.operation_of {
    decl_name = "to_real"; domain = [A.int_s]; range = A.real_s;
    interp = Some op_to_real; int_params = []
  } [Var 0 A.int_s] = Some A.ToReal)

let test_farkas_rounding_requires_integer_comparison () : Lemma True =
  let x = Var 0 A.int_s in
  let y = Var 1 A.real_s in
  let to_real = {
    decl_name = "to_real";
    domain = [A.int_s];
    range = A.real_s;
    interp = Some op_to_real;
    int_params = [];
  } in
  let int_lt = {
    decl_name = "<";
    domain = [A.int_s; A.int_s];
    range = bool_sort;
    interp = Some op_arith_lt;
    int_params = [];
  } in
  let real_lt = {
    decl_name = "<";
    domain = [A.real_s; A.real_s];
    range = bool_sort;
    interp = Some op_arith_lt;
    int_params = [];
  } in
  let five_int = App {
    decl_name = "5i";
    domain = [];
    range = A.int_s;
    interp = Some op_num_rational;
    int_params = [5; 1];
  } [] in
  let integer_bound = App int_lt [x; five_int] in
  let mixed_bound = App real_lt [App to_real [x]; y] in
  assert_norm (
    match A.prepare_literal (1, 1) true integer_bound with
    | Some c -> not c.strict /\ c.poly.cst = -4
    | None -> false);
  assert_norm (
    match A.prepare_literal (1, 1) true mixed_bound with
    | Some c -> c.strict
    | None -> false)
