module Z3PulseArithmeticRewriteTests
#lang-pulse

open Pulse.Lib.Pervasives
open Z3AstTheory
open Z3ValueTheory
open Z3ResolutionProofTheory
open Z3PulseProofChecker
module A = Z3LinearArithmeticAst
module C = Z3FocusedArithmeticRewrite

let x : expr = App { decl_name = "x"; domain = []; range = A.int_s;
                    interp = None; int_params = [] } []
let y : expr = App { decl_name = "y"; domain = []; range = A.int_s;
                    interp = None; int_params = [] } []
let num (n:int) : expr = App { decl_name = "num"; domain = []; range = A.int_s;
                              interp = Some op_num_rational; int_params = [n; 1] } []
let app (name:string) (op:int) (a b:expr) : expr =
  App { decl_name = name; domain = [A.int_s; A.int_s]; range = A.int_s;
        interp = Some op; int_params = [] } [a; b]
let add (a b:expr) = app "+" op_plus a b
let mul (a b:expr) = app "*" op_mul a b
let cmp (name:string) (op:int) (a b:expr) : expr =
  App { decl_name = name; domain = [A.int_s; A.int_s]; range = bool_sort;
        interp = Some op; int_params = [] } [a; b]
let rounded_source = cmp "<" op_arith_lt (mul (num 2) x) (num 5)
let rounded_target = cmp "<=" op_arith_le x (num 2)
let impossible = mk_eq_expr (mul (num 2) x) (num 5)
let lemma_integer_controls () : Lemma (
  C.check 64 rounded_source rounded_target /\ C.check 64 impossible false_expr /\
  not (C.check 64 rounded_source (cmp "<=" op_arith_le x (num 3)))) =
  assert_norm (C.check 64 rounded_source rounded_target);
  assert_norm (C.check 64 impossible false_expr);
  assert_norm (not (C.check 64 rounded_source (cmp "<=" op_arith_le x (num 3))))

fn test_integer_rounding ()
  requires emp
  ensures emp
{
  lemma_integer_controls ();
  let rounding = check_arithmetic_rewrite rounded_source rounded_target;
  assert (pure rounding);
  let gcd_fallback = check_arithmetic_rewrite impossible false_expr;
  assert (pure gcd_fallback);
  let off_by_one = check_arithmetic_rewrite rounded_source (cmp "<=" op_arith_le x (num 3));
  assert (pure (not off_by_one));
}

let lemma_wrong_factor () : Lemma
  (not (Z3FocusedArithmeticRewrite.check 64
    (mul x (add x y)) (add (mul x x) (mul y y)))) =
  assert_norm (not (Z3FocusedArithmeticRewrite.check 64
    (mul x (add x y)) (add (mul x x) (mul y y))))

let lemma_wrong_constant () : Lemma
  (not (Z3FocusedArithmeticRewrite.check 64 (add x (num 1)) x)) =
  assert_norm (not (Z3FocusedArithmeticRewrite.check 64 (add x (num 1)) x))

let lemma_positive () : Lemma (
  C.check 64 (add x (num 0)) x /\
  C.check 64 (mul (num 7) (num 9)) (num 63) /\
  C.check 64 (add (num 2147483647) (num 1)) (num 2147483648) /\
  C.check 64 (mul (num 2) (add x y)) (add (mul (num 2) x) (mul (num 2) y)) /\
  C.check 64 (add (mul x x) (mul x y)) (mul x (add x y)) /\
  C.check 64 (add (add (mul x x) (mul x y)) (num 1)) (add (mul x (add x y)) (num 1))) =
  assert_norm (C.check 64 (add x (num 0)) x);
  assert_norm (C.check 64 (mul (num 7) (num 9)) (num 63));
  assert_norm (C.check 64 (add (num 2147483647) (num 1)) (num 2147483648));
  assert_norm (C.check 64 (mul (num 2) (add x y)) (add (mul (num 2) x) (mul (num 2) y)));
  assert_norm (C.check 64 (add (mul x x) (mul x y)) (mul x (add x y)));
  assert_norm (C.check 64 (add (add (mul x x) (mul x y)) (num 1)) (add (mul x (add x y)) (num 1)))

fn test_certified_and_fallback ()
  requires emp
  ensures emp
{
  lemma_positive ();
  let identity = check_arithmetic_rewrite (add x (num 0)) x;
  assert (pure identity);
  let literal = check_arithmetic_rewrite (mul (num 7) (num 9)) (num 63);
  assert (pure literal);
  let overflow_fallback = check_arithmetic_rewrite
    (add (num 2147483647) (num 1)) (num 2147483648);
  assert (pure overflow_fallback);
  let distribute = check_arithmetic_rewrite
    (mul (num 2) (add x y)) (add (mul (num 2) x) (mul (num 2) y));
  assert (pure distribute);
  let nonlinear_fallback = check_arithmetic_rewrite
    (add (mul x x) (mul x y)) (mul x (add x y));
  assert (pure nonlinear_fallback);
  let context = check_arithmetic_rewrite
    (add (add (mul x x) (mul x y)) (num 1)) (add (mul x (add x y)) (num 1));
  assert (pure context);
  lemma_wrong_constant ();
  let wrong_constant = check_arithmetic_rewrite (add x (num 1)) x;
  assert (pure (not wrong_constant));
  lemma_wrong_factor ();
  let wrong_factor = check_arithmetic_rewrite
    (mul x (add x y)) (add (mul x x) (mul y y));
  assert (pure (not wrong_factor));
}
