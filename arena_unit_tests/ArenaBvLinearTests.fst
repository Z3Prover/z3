module ArenaBvLinearTests
#lang-pulse

open Pulse.Lib.Pervasives
open Z3.Ast.Syntax
open Z3.Ast.Tags
open Z3.Checker.InMemory
module BV = Z3.Bv.Syntax
module C = Z3.Bv.RewriteDispatch
module R = Z3.Proof.Clause

let variable (w:pos) (name:string) : expr =
  App { decl_name = name; domain = []; range = BV.bv_sort w;
        interp = None; int_params = [] } []
let binary (w:pos) (op:decl_kind) (a b:expr) : expr =
  App { decl_name = "binary"; domain = [BV.bv_sort w; BV.bv_sort w]; range = BV.bv_sort w;
        interp = Some op; int_params = [w] } [a; b]
let add (w:pos) (a b:expr) = binary w BV.op_add a b
let num (w:pos) (n:int) = BV.literal w n
let unary (w:pos) (op:decl_kind) (a:expr) : expr =
  App { decl_name = "unary"; domain = [BV.bv_sort w]; range = BV.bv_sort w;
        interp = Some op; int_params = [w] } [a]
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
  App { decl_name = "bad-sub"; domain = [BV.bv_sort 4]; range = BV.bv_sort 4;
        interp = Some BV.op_sub; int_params = [4] } [x]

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

fn test_linear_engine ()
  requires emp
  ensures emp
{
  lemma_linear_cases ();
  lemma_pulse_cases ();
  lemma_order_cases ();
  lemma_direct_cases ();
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
