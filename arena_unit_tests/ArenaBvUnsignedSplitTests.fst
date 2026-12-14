module ArenaBvUnsignedSplitTests

open Z3.Ast.Syntax
module B = Z3.Bv.Syntax
module R = Z3.Proof.Clause
module U = Z3.Bv.UnsignedSplit

let variable (w:pos) (name:string) : expr =
  App { decl_name = name; domain = []; range = B.bv_sort w;
        interp = None; int_params = [] } []

let word = variable 8 "a"
let low_word = variable 4 "h"
let prefix = B.concat 4 4 (B.literal 4 0) low_word
let upper_zero = R.mk_eq_expr (B.order_slice 8 7 4 word) (B.literal 4 0)
let low_part = B.order_slice 8 3 0 word

let right_pair () : expr & expr =
  let lower = B.unsigned 4 B.op_ule low_part (B.order_slice 8 3 0 prefix) in
  B.unsigned 8 B.op_ule word prefix,
  App (R.and_decl [upper_zero; lower]) [upper_zero; lower]

let left_pair () : expr & expr =
  B.unsigned 8 B.op_ule prefix word,
  App U.implies_decl [upper_zero;
    B.unsigned 4 B.op_ule (B.order_slice 8 3 0 prefix) low_part]

let numeral_pair () : expr & expr =
  let numeral = B.literal 8 10 in
  B.unsigned 8 B.op_ule numeral word,
  App U.implies_decl [upper_zero;
    B.unsigned 4 B.op_ule (B.order_slice 8 3 0 numeral) low_part]

let wide_pair (w:pos{w > 1}) : expr & expr =
  let a = variable w "wide" in
  let b = B.concat (w - 1) 1 (B.literal (w - 1) 0) (variable 1 "bit") in
  let guard = R.mk_eq_expr (B.order_slice w (w - 1) 1 a) (B.literal (w - 1) 0) in
  let lower = B.unsigned 1 B.op_ule (B.order_slice w 0 0 a) (B.order_slice w 0 0 b) in
  B.unsigned w B.op_ule a b,
  App (R.and_decl [guard; lower]) [guard; lower]

let wide_numeral_pair (target_value:int) : expr & expr =
  let a = variable 66 "wide" in
  let guard = R.mk_eq_expr (B.order_slice 66 65 65 a) (B.literal 1 0) in
  B.unsigned 66 B.op_ule (B.literal 66 (pow2 64 + 5)) a,
  App U.implies_decl [guard;
    B.unsigned 65 B.op_ule
      (B.order_slice 66 64 0 (B.literal 66 target_value)) (B.order_slice 66 64 0 a)]

let positive_cases () : bool =
  let a, b = right_pair () in
  let c, d = left_pair () in
  let e, f = numeral_pair () in
  let g, h = wide_pair 65 in
  let i, j = wide_numeral_pair (pow2 64 + 5) in
  U.check a b && U.check b a && U.check c d && U.check e f &&
  U.check g h && U.check i j

let negative_cases () : bool =
  let a, b = left_pair () in
  let lower = B.unsigned 4 B.op_ule (B.order_slice 8 3 0 prefix) low_part in
  let wrong_connective = App (R.and_decl [upper_zero; lower]) [upper_zero; lower] in
  let opaque_implication = App {U.implies_decl with interp = None} [upper_zero; lower] in
  let bad_prefix = B.concat 4 4 (B.literal 4 1) low_word in
  let extra = match a with App f args -> App {f with int_params = [8; 4]} args | _ -> a in
  let wide, truncated = wide_numeral_pair 5 in
  not (U.check a wrong_connective) &&
  not (U.check a opaque_implication) &&
  not (U.check (B.unsigned 8 B.op_ule bad_prefix word) b) &&
  not (U.check extra b) &&
  not (U.check wide truncated)

let test_splits () : Lemma True =
  assert_norm (positive_cases ());
  assert_norm (negative_cases ())
