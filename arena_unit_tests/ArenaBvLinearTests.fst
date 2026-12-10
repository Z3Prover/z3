module ArenaBvLinearTests
#lang-pulse

open Pulse.Lib.Pervasives
open Z3AstTheory
open Z3OperatorTags
open Z3PulseProofChecker
module BV = Z3BvSyntax
module C = Z3FocusedBvRewrite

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
  Z3BvLinear.normalize 0 4 x == None) =
  assert_norm (linear_cases 1);
  assert_norm (linear_cases 8);
  assert_norm (linear_cases 65);
  assert_norm (linear_cases 256);
  assert_norm (not (C.check (add 4 x x) (binary 4 BV.op_mul (num 4 3) x)));
  assert_norm (not (C.check (binary 4 BV.op_mul x y) (binary 4 BV.op_mul x x)));
  assert_norm (not (C.check malformed x));
  assert_norm (Z3BvLinear.normalize 0 4 x == None)

let lemma_pulse_cases () : Lemma (
  C.check (add 4 x x) (binary 4 BV.op_mul (num 4 2) x) /\
  C.check (binary 4 BV.op_sub (add 4 x y) y) x /\
  C.check (add 4 x (unary 4 BV.op_not x)) (num 4 15)) =
  assert_norm (C.check (add 4 x x) (binary 4 BV.op_mul (num 4 2) x));
  assert_norm (C.check (binary 4 BV.op_sub (add 4 x y) y) x);
  assert_norm (C.check (add 4 x (unary 4 BV.op_not x)) (num 4 15))

fn test_linear_engine ()
  requires emp
  ensures emp
{
  lemma_linear_cases ();
  lemma_pulse_cases ();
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
