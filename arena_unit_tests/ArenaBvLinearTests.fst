module ArenaBvLinearTests
#lang-pulse

open Pulse.Lib.Pervasives
open Z3.Ast.Syntax
open Z3.Ast.Tags
open Z3.Checker.BvRewrite
module BV = Z3.Bv.Syntax
module C = Z3.Bv.RewriteDispatch
module R = Z3.Proof.Clause
module Signed = Z3.Bv.Signed
module Sem = Z3.Bv.Semantics
module U = FStar.UInt
module T = ArenaBvBuilders

let variable = T.variable
let binary = T.binary
let add = T.add
let num = T.num
let unary = T.unary
let x = variable 4 "x"
let y = variable 4 "y"

let linear_cases (w:pos) : bool =
  let a = variable w "a" in let b = variable w "b" in
  let twice e = binary w BV.op_mul (num w (2 % pow2 w)) e in
  let nonlinear = binary w BV.op_mul a b in
  C.check (add w a a) (twice a) &&
  C.check (binary w BV.op_sub (add w a b) b) a &&
  C.check (add w a (unary w BV.op_neg a)) (num w 0) &&
  C.check (add w a (unary w BV.op_not a)) (num w (pow2 w - 1)) &&
  C.check (twice (add w a b)) (add w (twice a) (twice b)) &&
  C.check (add w nonlinear nonlinear) (twice nonlinear)

let malformed : expr =
  App { decl_name = "bad-sub"; domain = []; range = BV.bv_sort 4;
        interp = Some BV.op_sub; int_params = [4] } [x]

let subtraction_cases : list (expr & expr) =
  let sub w args = T.nary w BV.op_sub args in
  let z = variable 4 "z" in
  let source = sub 4 [x; y; z] in
  let decl = App?.decl source in
  let lowered = add 4 x (add 4 (unary 4 BV.op_neg y) (unary 4 BV.op_neg z)) in
  let wide = variable 65 "wide" in
  [(sub 4 [x], x);
   (sub 4 [x; y], binary 4 BV.op_sub x y);
   (source, binary 4 BV.op_sub (binary 4 BV.op_sub x y) z);
   (source, lowered);
   (sub 4 [x; y; z; y], sub 4 [binary 4 BV.op_sub x y; z; y]);
   (sub 8 [num 8 1; num 8 2; num 8 3], num 8 252);
   (sub 65 [wide], wide);
   (sub 65 [wide; num 65 1; num 65 2], binary 65 BV.op_sub wide (num 65 3));
   (source, binary 4 BV.op_sub x (binary 4 BV.op_sub y z));
   (source, binary 4 BV.op_sub x y);
   (source, sub 4 [y; x; z]);
   (sub 4 [], num 4 0);
   (App { decl with domain = [BV.bv_sort 4] } [x; y; z], lowered);
   (App { decl with range = BV.bv_sort 8 } [x; y; z], lowered);
   (App { decl with interp = None } [x; y; z], lowered);
   (App { decl with int_params = [4; 0] } [x; y; z], lowered);
   (sub 4 [x; y; num 8 0], binary 4 BV.op_sub x y);
   (sub 4 [Var 0 (BV.bv_sort 4)], Var 0 (BV.bv_sort 4))]

let subtraction_cases_length () : Lemma (FStar.List.Tot.length subtraction_cases == 18) =
  assert_norm (FStar.List.Tot.length subtraction_cases == 18)

fn run (index:FStar.UInt32.t)
  requires emp
  returns result:FStar.UInt32.t
  ensures emp
{
  if (FStar.UInt32.v index >= 40200 && FStar.UInt32.v index < 40218) {
    subtraction_cases_length ();
    let a, b = FStar.List.Tot.index subtraction_cases (FStar.UInt32.v index - 40200);
    ArenaReplay.check (Z3.Proof.Semantics.Rewrite a b) a b
  } else {
    FStar.UInt32.uint_to_t 4294967295
  }
}

let lemma_linear_cases () : Lemma (
  linear_cases 1 /\ linear_cases 8 /\ linear_cases 65 /\ linear_cases 256 /\
  not (C.check (add 4 x x) (binary 4 BV.op_mul (num 4 3) x)) /\
  not (C.check (binary 4 BV.op_mul x y) (binary 4 BV.op_mul x x)) /\
  not (C.check malformed x) /\
  Z3.Bv.Linear.normalize 0 4 x == None) =
  assert_norm (linear_cases 1);
  assert_norm (linear_cases 8);
  assert_norm (linear_cases 65);
  assert_norm (linear_cases 256);
  assert_norm (not (C.check (add 4 x x) (binary 4 BV.op_mul (num 4 3) x)));
  assert_norm (not (C.check (binary 4 BV.op_mul x y) (binary 4 BV.op_mul x x)));
  assert_norm (not (C.check malformed x));
  assert_norm (Z3.Bv.Linear.normalize 0 4 x == None)

let lemma_pulse_cases () : Lemma (
  C.check (add 4 x x) (binary 4 BV.op_mul (num 4 2) x) /\
  C.check (binary 4 BV.op_sub (add 4 x y) y) x /\
  C.check (add 4 x (unary 4 BV.op_not x)) (num 4 15)) =
  assert_norm (C.check (add 4 x x) (binary 4 BV.op_mul (num 4 2) x));
  assert_norm (C.check (binary 4 BV.op_sub (add 4 x y) y) x);
  assert_norm (C.check (add 4 x (unary 4 BV.op_not x)) (num 4 15))

let order_left = variable 8 "order-left"
let order_right = variable 8 "order-right"
let order_source = BV.unsigned 8 BV.op_ult order_left order_right
let order_target = R.mk_not_expr (BV.unsigned 8 BV.op_ule order_right order_left)
let order_wrong_direction = R.mk_not_expr (BV.unsigned 8 BV.op_ule order_left order_right)
let order_reflexive = BV.unsigned 8 BV.op_ule order_left order_left
let order_parameters = App { (App?.decl order_reflexive) with int_params = [8; 0] } [order_left; order_left]
let order_width = BV.unsigned 4 BV.op_ule order_left order_left
let order_range = App { (App?.decl order_reflexive) with range = BV.bv_sort 1 } [order_left; order_left]
let order_empty = App { (App?.decl order_reflexive) with domain = [] } []
let order_unknown = App { (App?.decl order_reflexive) with interp = None } [order_left; order_left]
let order_over_limit = BV.unsigned 4097 BV.op_ule (variable 4097 "a") (variable 4097 "a")
let order_unscoped = BV.unsigned 8 BV.op_ule (Var 0 (BV.bv_sort 8)) (Var 0 (BV.bv_sort 8))
let order_guard = App { decl_name = "order-guard"; domain = []; range = bool_sort;
                        interp = None; int_params = [] } []
let order_mixed_source = R.mk_eq_expr
  (App (BV.term_ite_decl (BV.bv_sort 8)) [order_guard; num 8 1; order_left]) (num 8 1)
let order_mixed_target = BV.numeral_branch order_guard order_left (num 8 1) true
let order_mixed_wrong = BV.numeral_branch order_guard order_left (num 8 1) false

let order_cases (w:pos) : bool =
  let a = variable w "a" in let b = variable w "b" in
  C.check (BV.unsigned w BV.op_ule a a) R.true_expr &&
  C.check (BV.unsigned w BV.op_ult a a) R.false_expr &&
  C.check (BV.unsigned w BV.op_uge a a) R.true_expr &&
  C.check (BV.unsigned w BV.op_ult a b) (R.mk_not_expr (BV.unsigned w BV.op_ule b a)) &&
  C.check (BV.unsigned w BV.op_uge a b) (BV.unsigned w BV.op_ule b a) &&
  C.check (BV.unsigned w BV.op_ule (num w 0) a) R.true_expr

let lemma_order_cases () : Lemma True =
  assert_norm (order_cases 1);
  assert_norm (order_cases 8);
  assert_norm (order_cases 65);
  assert_norm (order_cases 256);
  assert_norm (order_cases 4096);
  assert_norm (C.check order_target order_source);
  assert_norm (C.check order_mixed_source order_mixed_target);
  assert_norm (not (C.check order_reflexive R.false_expr));
  assert_norm (not (C.check order_source order_wrong_direction));
  assert_norm (not (C.check order_parameters R.true_expr));
  assert_norm (not (C.check order_width R.true_expr));
  assert_norm (not (C.check order_range R.true_expr));
  assert_norm (not (C.check order_empty R.true_expr));
  assert_norm (not (C.check order_unknown R.true_expr));
  assert_norm (not (C.check order_over_limit R.true_expr));
  assert_norm (not (C.check order_unscoped R.true_expr));
  assert_norm (not (C.check order_mixed_source order_mixed_wrong))

let unit_source (w:pos) =
  R.mk_eq_expr (binary w BV.op_mul (num w (3 % pow2 w)) (variable w "unit")) (num w (6 % pow2 w))
let unit_target (w:pos) = R.mk_eq_expr (variable w "unit") (num w (2 % pow2 w))
let nonunit_source (w:pos) =
  R.mk_eq_expr (binary w BV.op_mul (num w (2 % pow2 w)) (variable w "unit")) (num w 0)
let nonunit_target (w:pos) = R.mk_eq_expr (variable w "unit") (num w 0)
let malformed_equation =
  App { (R.eq_decl (BV.bv_sort 8)) with int_params = [8] }
    [variable 8 "a"; variable 8 "b"]
let malformed_division =
  App { (App?.decl (binary 8 BV.op_udiv (variable 8 "a") (num 8 1))) with int_params = [8; 0] }
    [variable 8 "a"; num 8 1]

let direct_cases (w:pos) : bool =
  let a = variable w "a" in let b = variable w "b" in
  let zero = num w 0 in let one = num w 1 in let all = num w (pow2 w - 1) in
  C.check (binary w BV.op_mul a b) (binary w BV.op_mul b a) &&
  C.check (unit_source w) (unit_target w) &&
  not (C.check (nonunit_source w) (nonunit_target w)) &&
  C.check (binary w BV.op_udiv a one) a &&
  C.check (binary w BV.op_urem a one) zero &&
  C.check (binary w BV.op_udiv a zero) all &&
  C.check (binary w BV.op_urem a zero) a &&
  C.check (binary w BV.op_urem zero a) zero &&
  C.check (binary w BV.op_urem (add w all a) a) (add w all a) &&
  not (C.check (binary w BV.op_udiv a zero) zero) &&
  C.check (BV.unsigned w BV.op_ult a zero) R.false_expr &&
  C.check (BV.unsigned w BV.op_ult all a) R.false_expr &&
  C.check (BV.unsigned w BV.op_ult zero all) R.true_expr &&
  C.check (BV.unsigned w BV.op_ule all zero) R.false_expr &&
  C.check (BV.unsigned w BV.op_ult a zero)
    (R.mk_not_expr (BV.unsigned w BV.op_ule zero a)) &&
  C.check (BV.unsigned w BV.op_ule a zero) (R.mk_eq_expr a zero) &&
  C.check (BV.unsigned w BV.op_ule all a) (R.mk_eq_expr all a) &&
  C.check (R.mk_eq_expr zero all) R.false_expr &&
  C.check (App (BV.term_ite_decl (BV.bv_sort w)) [R.mk_eq_expr a b; a; b]) b &&
  not (C.check (App (BV.term_ite_decl (BV.bv_sort w)) [R.mk_eq_expr a b; a; b]) a)

let lemma_direct_cases () : Lemma True =
  assert_norm (direct_cases 1);
  assert_norm (direct_cases 8);
  assert_norm (direct_cases 65);
  assert_norm (direct_cases 256);
  assert_norm (not (C.check malformed_equation (R.mk_eq_expr (variable 8 "a") (variable 8 "b"))));
  assert_norm (not (C.check malformed_division (variable 8 "a")));
  assert_norm (not (C.check
    (binary 8 BV.op_urem (add 8 (num 8 1) (variable 8 "a")) (variable 8 "a"))
    (add 8 (num 8 1) (variable 8 "a"))));
  assert_norm (not (C.check (unit_source 8) (R.mk_eq_expr (variable 8 "unit") (num 8 3))))

let signed_cases (w:pos) : bool =
  let a = variable w "signed-a" in let b = variable w "signed-b" in
  let lo = num w (pow2 (w - 1)) in let hi = num w (pow2 (w - 1) - 1) in
  let all = num w (pow2 w - 1) in
  C.check (Signed.compare w BV.op_sle a a) R.true_expr &&
  C.check (Signed.compare w BV.op_slt a a) R.false_expr &&
  C.check (Signed.compare w BV.op_sle lo a) R.true_expr &&
  C.check (Signed.compare w BV.op_sle a hi) R.true_expr &&
  C.check (Signed.compare w BV.op_slt a lo) R.false_expr &&
  C.check (Signed.compare w BV.op_sle a lo) (R.mk_eq_expr a lo) &&
  C.check (Signed.compare w BV.op_sle hi a) (R.mk_eq_expr hi a) &&
  C.check (Signed.compare w BV.op_slt a b) (R.mk_not_expr (Signed.compare w BV.op_sle b a)) &&
  C.check (Signed.compare w BV.op_sge a b) (Signed.compare w BV.op_sle b a) &&
  C.check (binary w BV.op_sdiv a all) (Signed.negation w a) &&
  C.check (binary w BV.op_srem a all) (num w 0) &&
  C.check (binary w BV.op_smod a all) (num w 0) &&
  C.check (binary w BV.op_srem a (num w 0)) a &&
  C.check (binary w BV.op_smod a (num w 0)) a &&
  not (C.check (Signed.compare w BV.op_sle a lo) R.true_expr) &&
  not (C.check (Signed.compare w BV.op_slt a b) (R.mk_not_expr (Signed.compare w BV.op_sle a b)))

let signed_source = Signed.compare 8 BV.op_sle (variable 8 "signed") (num 8 128)
let signed_malformed =
  App { (App?.decl signed_source) with int_params = [8; 0] } (App?.args signed_source)
let signed_opaque =
  App { (App?.decl signed_source) with interp = None } (App?.args signed_source)

let lemma_signed_cases () : Lemma True =
  assert_norm (signed_cases 1);
  assert_norm (signed_cases 8);
  assert_norm (signed_cases 65);
  assert_norm (signed_cases 256);
  assert_norm (not (C.check signed_malformed R.true_expr));
  assert_norm (not (C.check signed_opaque (R.mk_eq_expr (variable 8 "signed") (num 8 128))));
  assert_norm (C.check (binary 8 BV.op_sdiv (variable 8 "s") (num 8 1)) (variable 8 "s"));
  assert_norm (C.check (binary 8 BV.op_sdiv (num 8 249) (num 8 3)) (num 8 254));
  assert_norm (C.check (binary 8 BV.op_srem (num 8 249) (num 8 3)) (num 8 255));
  assert_norm (C.check (binary 8 BV.op_smod (num 8 249) (num 8 3)) (num 8 2));
  assert_norm (C.check (binary 8 BV.op_smod (num 8 7) (num 8 253)) (num 8 254));
  assert_norm (C.check (binary 8 BV.op_sdiv (num 8 128) (num 8 255)) (num 8 128));
  assert_norm (C.check (binary 8 BV.op_sdiv (num 8 128) (num 8 0)) (num 8 1));
  assert_norm (C.check (binary 8 BV.op_sdiv (num 8 1) (num 8 0)) (num 8 255));
  assert_norm (not (C.check (binary 8 BV.op_smod (num 8 249) (num 8 3)) (num 8 255)))

#push-options "--fuel 0 --ifuel 0 --z3rlimit 10 --using_facts_from 'Prims FStar.UInt Z3.Bv.Semantics'"
let lemma_signed_foundations () : Lemma True =
  assert_norm (pow2 1 == 2 /\ pow2 7 == 128 /\ pow2 8 == 256 /\ pow2 16 == 65536);
  U.shift_right_value_lemma #8 1 1;
  assert (Sem.bvashr #8 1 1 == 0);
  U.lemma_lognot_value_mod #8 128;
  U.shift_right_value_lemma #8 (U.lognot #8 128) 8;
  U.lemma_lognot_value_mod #8 (U.shift_right #8 (U.lognot #8 128) 8);
  assert (Sem.bvashr #8 128 8 == 255);
  U.lemma_zero_extends #8 8 1;
  assert (Sem.bv_sign_extend #8 8 1 == 1);
  U.lemma_zero_extends #8 8 (U.lognot #8 128);
  U.lemma_lognot_value_mod #16 (U.zero_extends #8 8 (U.lognot #8 128));
  assert (Sem.bv_sign_extend #8 8 128 == 65408)
#pop-options

let signed_prefix (w:pos) : expr =
  let k = variable 1 "concat-k" in
  Signed.compare (w+1) BV.op_sle
    (BV.concat 1 w k (variable w "concat-a"))
    (BV.concat 1 w k (variable w "concat-b"))

let signed_postfix (w:pos) : expr =
  let k = variable 1 "concat-k" in
  Signed.compare (w+1) BV.op_sle
    (BV.concat w 1 (variable w "concat-a") k)
    (BV.concat w 1 (variable w "concat-b") k)

let signed_concat_cases (w:pos) : bool =
  let a = variable w "concat-a" in let b = variable w "concat-b" in
  C.check (signed_prefix w) (BV.unsigned w BV.op_ule a b) &&
  C.check (BV.unsigned w BV.op_ule a b) (signed_prefix w) &&
  C.check (signed_postfix w) (Signed.compare w BV.op_sle a b) &&
  C.check (Signed.compare (w+1) BV.op_sle (BV.concat 1 w (num 1 0) a)
    (BV.concat 1 w (num 1 0) b)) (BV.unsigned w BV.op_ule a b) &&
  C.check (Signed.compare (w+2) BV.op_sle (BV.concat 2 w (num 2 3) a)
    (BV.concat 2 w (num 2 3) b)) (BV.unsigned w BV.op_ule a b) &&
  not (C.check (signed_prefix w) (Signed.compare w BV.op_sle a b)) &&
  not (C.check (signed_postfix w) (BV.unsigned w BV.op_ule a b)) &&
  not (C.check (signed_prefix w) (BV.unsigned w BV.op_ule b a)) &&
  C.check (binary w BV.op_srem (num w 0) a) (num w 0) &&
  C.check (binary w BV.op_smod (num w 0) a) (num w 0) &&
  C.check (binary w BV.op_srem (num w 0) a) (binary w BV.op_urem (num w 0) a) &&
  C.check (binary w BV.op_smod (num w 0) a) (binary w BV.op_urem (num w 0) a) &&
  not (C.check (binary w BV.op_sdiv (num w 0) a) (num w 0)) &&
  not (C.check (binary w BV.op_srem (num w 0) a) (num w 1)) &&
  not (Signed.check a b)

let signed_concat_malformed : expr =
  let original = BV.concat 1 8 (num 1 0) (variable 8 "concat-a") in
  Signed.compare 9 BV.op_sle
    (App { (App?.decl original) with int_params = [2; 7] } (App?.args original))
    (BV.concat 1 8 (num 1 0) (variable 8 "concat-b"))

let lemma_signed_concat_cases () : Lemma True =
  assert_norm (signed_concat_cases 1);
  assert_norm (signed_concat_cases 8);
  assert_norm (signed_concat_cases 65);
  assert_norm (signed_concat_cases 256);
  assert_norm (not (C.check signed_concat_malformed
    (BV.unsigned 8 BV.op_ule (variable 8 "concat-a") (variable 8 "concat-b"))));
  assert_norm (C.check (Signed.compare 8 BV.op_sgt (variable 8 "a") (variable 8 "b"))
    (R.mk_not_expr (Signed.compare 8 BV.op_sle (variable 8 "a") (variable 8 "b"))))

let choice (w:pos) (c t u:expr) : expr =
  App (BV.term_ite_decl (BV.bv_sort w)) [c; t; u]

let sign_test (w:pos) (k:nat) (a:expr) : expr =
  App { decl_name = "bit2bool"; domain = [BV.bv_sort w]; range = bool_sort;
        interp = Some BV.op_bit2bool; int_params = [w; k] } [a]

let zero_quotient (w:pos) (a:expr) : expr =
  choice w (sign_test w (w-1) a) (num w 1) (num w (pow2 w - 1))

let prefix_order (w:pos) (x y:int) : expr =
  BV.unsigned (2+w) BV.op_ule
    (BV.concat 2 w (num 2 x) (variable w "prefix-a"))
    (BV.concat 2 w (num 2 y) (variable w "prefix-b"))

let hoist_source (w:pos) : expr =
  let a = variable w "ha" in let b = variable w "hb" in let d = variable w "hd" in
  add w d (choice w order_guard (add w a b) (add w a d))

let hoist_target (w:pos) (swapped:bool) : expr =
  let a = variable w "ha" in let b = variable w "hb" in let d = variable w "hd" in
  add w d (add w a (choice w order_guard (if swapped then d else b) (if swapped then b else d)))

let malformed_symbolic_shift (w:pos) : expr =
  let e = binary w BV.op_ashr (num w 0) (variable w "count") in
  App { (App?.decl e) with int_params = [w; 0] } (App?.args e)

let bridge_cases (w:pos) : bool =
  let a = variable w "shift-a" in
  let shifted op = binary w op (num w 0) a in
  let divided = binary w BV.op_sdiv a (num w 0) in
  C.check (shifted BV.op_ashr) (num w 0) &&
  C.check (shifted BV.op_lshr) (num w 0) &&
  C.check (shifted BV.op_shl) (num w 0) &&
  not (C.check (malformed_symbolic_shift w) (num w 0)) &&
  not (C.check (shifted BV.op_ashr) (num w 1)) &&
  not (C.check (binary w BV.op_ashr (num w (pow2 w - 1)) a) (num w 0)) &&
  C.check divided (zero_quotient w a) &&
  C.check (zero_quotient w a) divided &&
  not (C.check divided (num w 0)) &&
  C.check (prefix_order w 1 2) R.true_expr &&
  C.check (prefix_order w 2 1) R.false_expr &&
  not (C.check (prefix_order w 1 1) R.true_expr) &&
  C.check (hoist_source w) (hoist_target w false) &&
  not (C.check (hoist_source w) (hoist_target w true))

let lemma_bridge_cases () : Lemma True =
  assert_norm (bridge_cases 1);
  assert_norm (bridge_cases 8);
  assert_norm (bridge_cases 65);
  assert_norm (bridge_cases 256);
  assert_norm (not (C.check
    (binary 8 BV.op_sdiv (variable 8 "s") (num 8 0))
    (choice 8 (sign_test 8 6 (variable 8 "s")) (num 8 1) (num 8 255))))

let bit_alias (one:bool) : expr =
  App { decl_name = if one then "bit1" else "bit0"; domain = []; range = BV.bv_sort 1;
        interp = Some (if one then BV.op_bit1 else BV.op_bit0); int_params = [1] } []

let word_definition (w:pos) (op:decl_kind) (args:list expr) : expr =
  App { decl_name = "word-definition"; domain = FStar.List.Tot.map (fun _ -> BV.bv_sort w) args;
        range = BV.bv_sort 1; interp = Some op; int_params = [w] } args

let comparison_source (w:pos) : expr =
  word_definition w BV.op_comp [variable w "definition-a"; variable w "definition-b"]

let comparison_target (w:pos) (swapped:bool) : expr =
  choice 1 (R.mk_eq_expr (variable w "definition-a") (variable w "definition-b"))
    (num 1 (if swapped then 0 else 1)) (num 1 (if swapped then 1 else 0))

let reduction_source (w:pos) (all:bool) : expr =
  word_definition w (if all then BV.op_redand else BV.op_redor) [variable w "definition-a"]

let reduction_target (w:pos) (all:bool) : expr =
  let eq = R.mk_eq_expr (variable w "definition-a") (num w (if all then pow2 w - 1 else 0)) in
  choice 1 (if all then eq else R.mk_not_expr eq) (num 1 1) (num 1 0)

let boolean_variable (name:string) : expr =
  App { decl_name = name; domain = []; range = bool_sort; interp = None; int_params = [] } []

let full_adder (carry:bool) : expr =
  App { decl_name = if carry then "carry" else "xor3";
        domain = [bool_sort; bool_sort; bool_sort]; range = bool_sort;
        interp = Some (if carry then BV.op_carry else BV.op_xor3); int_params = [] }
    [boolean_variable "p"; boolean_variable "q"; boolean_variable "c"]

let full_adder_target (carry:bool) : expr =
  let p = boolean_variable "p" in let q = boolean_variable "q" in let c = boolean_variable "c" in
  if carry then
    let pq = App (R.and_decl [p; q]) [p; q] in
    let pc = App (R.and_decl [p; c]) [p; c] in
    let qc = App (R.and_decl [q; c]) [q; c] in
    App (R.or_decl [pq; pc; qc]) [pq; pc; qc]
  else App Z3.Bool.Syntax.boolean_xor_decl [App Z3.Bool.Syntax.boolean_xor_decl [p; q]; c]

let changed_definition (e:expr) (f:func_decl) : expr =
  match e with App _ args -> App f args | _ -> e

let definition_cases (w:pos) : bool =
  C.check (comparison_source w) (comparison_target w false) &&
  C.check (comparison_target w false) (comparison_source w) &&
  C.check (reduction_source w false) (reduction_target w false) &&
  C.check (reduction_source w true) (reduction_target w true) &&
  not (C.check (comparison_source w) (comparison_target w true)) &&
  not (C.check (reduction_source w true)
    (choice 1 (R.mk_eq_expr (variable w "definition-a") (num w (pow2 w - 1)))
      (num 1 0) (num 1 1)))

let definition_metadata_cases () : bool =
  let a = comparison_source 8 in let f = App?.decl a in
  let c = full_adder true in let g = App?.decl c in
  let b = bit_alias true in
  not (C.check (changed_definition a {f with int_params=[8; 0]}) (comparison_target 8 false)) &&
  not (C.check (changed_definition a {f with range=BV.bv_sort 8}) (comparison_target 8 false)) &&
  not (C.check (changed_definition a {f with interp=None; decl_name="bvcomp"}) (comparison_target 8 false)) &&
  not (C.check (word_definition 8 BV.op_comp [variable 8 "definition-a"]) (num 1 1)) &&
  not (C.check (word_definition 8 BV.op_redor [Var 0 (BV.bv_sort 8)]) (reduction_target 8 false)) &&
  not (C.check (changed_definition c {g with int_params=[0]}) (full_adder_target true)) &&
  not (C.check (changed_definition c {g with interp=None}) (full_adder_target true)) &&
  not (C.check (changed_definition b {(App?.decl b) with int_params=[8]; range=BV.bv_sort 8}) (num 8 1))

let lemma_definition_cases () : Lemma True =
  assert_norm (definition_cases 1);
  assert_norm (definition_cases 8);
  assert_norm (definition_cases 65);
  assert_norm (definition_cases 256);
  assert_norm (C.check (bit_alias false) (num 1 0));
  assert_norm (C.check (bit_alias true) (num 1 1));
  assert_norm (not (C.check (bit_alias true) (num 1 0)));
  assert_norm (C.check (full_adder true) (full_adder_target true));
  assert_norm (C.check (full_adder false) (full_adder_target false));
  assert_norm (not (C.check (full_adder true) (full_adder_target false)));
  assert_norm (definition_metadata_cases ())

fn test_linear_engine ()
  requires emp
  ensures emp
{
  lemma_linear_cases ();
  lemma_pulse_cases ();
  lemma_order_cases ();
  lemma_direct_cases ();
  lemma_signed_cases ();
  lemma_signed_foundations ();
  lemma_signed_concat_cases ();
  lemma_bridge_cases ();
  lemma_definition_cases ();
  let collected = check_bitvector_rewrite (add 4 x x) (binary 4 BV.op_mul (num 4 2) x);
  assert (pure collected);
  let cancelled = check_bitvector_rewrite (binary 4 BV.op_sub (add 4 x y) y) x;
  assert (pure cancelled);
  let complemented = check_bitvector_rewrite (add 4 x (unary 4 BV.op_not x)) (num 4 15);
  assert (pure complemented);
  let wrong_coefficient = check_bitvector_rewrite (add 4 x x) (binary 4 BV.op_mul (num 4 3) x);
  assert (pure (not wrong_coefficient));
  let bad_shape = check_bitvector_rewrite malformed x;
  assert (pure (not bad_shape));
}
