module Z3.Arith.Real.RewriteConsecutiveTests

open Z3.Ast.Syntax
open Z3.Ast.Tags
module A = Z3.Arith.Linear.Syntax
module B = Z3.Arith.Real.RewriteBoundTests
module P = Z3.Arith.Real.RewriteConsecutive
module R = Z3.Proof.Clause

let shifted (x:expr) (n:int) = B.add x (B.number (get_sort x) n)

let integer_cases () : Lemma True =
  assert_norm (P.check (B.ge (B.mul B.x (shifted B.x 1)) B.zero) R.true_expr);
  assert_norm (P.check (B.ge (B.mul (shifted B.x 1) B.x) B.zero) R.true_expr);
  assert_norm (P.check (B.ge (B.mul B.x (shifted B.x (-1))) B.zero) R.true_expr);
  assert_norm (P.check (B.ge (B.mul (shifted B.x (-1)) B.x) B.zero) R.true_expr)

let refusals () : Lemma True =
  assert_norm (not (P.check (B.ge (B.mul B.x (shifted B.x 1)) B.zero) R.false_expr));
  assert_norm (not (P.check (B.ge (B.mul B.x (shifted B.x 2)) B.zero) R.true_expr));
  assert_norm (not (P.check (B.ge (B.mul B.x (shifted B.x (-2))) B.zero) R.true_expr));
  assert_norm (not (P.check (B.gt (B.mul B.x (shifted B.x 1)) B.zero) R.true_expr));
  assert_norm (not (P.check (B.ge (B.mul B.x (shifted B.y 1)) B.zero) R.true_expr));
  assert_norm (not (P.check
    (B.ge (B.mul B.r (shifted B.r 1)) (B.number A.real_s 0)) R.true_expr));
  assert_norm (not (P.check
    (B.ge (B.mul B.r (shifted B.r (-1))) (B.number A.real_s 0)) R.true_expr));
  assert_norm (not (P.check
    (B.ge (B.binary A.int_s "*" op_arith_mul B.x
      (App { decl_name = "+"; domain = [A.int_s; A.int_s]; range = A.int_s;
             interp = Some op_arith_add; int_params = [1] } [B.x; B.number A.int_s 1]))
      B.zero) R.true_expr))
