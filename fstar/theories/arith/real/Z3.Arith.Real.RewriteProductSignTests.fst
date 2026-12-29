module Z3.Arith.Real.RewriteProductSignTests

open Z3.Ast.Syntax
open Z3.Ast.Tags
module B = Z3.Arith.Real.RewriteBoundTests
module P = Z3.Arith.Real.RewriteProductSign
module R = Z3.Proof.Clause
module Z = Z3.Arith.Real.RewriteZeroTests

let target (x y:expr) : expr =
  let c = B.number (get_sort x) 0 in
  Z.disjunction (P.different_signs x y c) (Z.disjunction (Z.zero x) (Z.zero y))

let integer_product ()
  : Lemma (P.check (B.le (B.mul B.x B.y) B.zero) (target B.x B.y)) =
  assert_norm (P.check (B.le (B.mul B.x B.y) B.zero) (target B.x B.y))

let factored_product ()
  : Lemma (P.check (B.le (B.add (B.mul B.x B.y) (B.mul B.x B.x)) B.zero)
             (target B.x (B.add B.y B.x))) =
  assert_norm (P.check (B.le (B.add (B.mul B.x B.y) (B.mul B.x B.x)) B.zero)
    (target B.x (B.add B.y B.x)))

let real_product ()
  : Lemma (P.check (B.le (B.mul B.t B.r) (B.number (get_sort B.r) 0))
             (target B.r B.t)) =
  assert_norm (P.check (B.le (B.mul B.t B.r) (B.number (get_sort B.r) 0))
    (target B.r B.t))

let changed_operands_and_bound ()
  : Lemma (not (P.check (B.le (B.mul B.x B.x) B.zero) (target B.x B.y)) /\
           not (P.check (B.lt (B.mul B.x B.y) B.zero) (target B.x B.y)) /\
           not (P.check (B.le (B.mul B.x B.y) B.minus_one) (target B.x B.y))) =
  assert_norm (not (P.check (B.le (B.mul B.x B.x) B.zero) (target B.x B.y)));
  assert_norm (not (P.check (B.lt (B.mul B.x B.y) B.zero) (target B.x B.y)));
  assert_norm (not (P.check (B.le (B.mul B.x B.y) B.minus_one) (target B.x B.y)))

let wrong_sign_and_missing_zero ()
  : Lemma (
      not (P.check (B.le (B.mul B.x B.y) B.zero)
        (Z.disjunction (R.mk_eq_expr (B.ge B.x B.zero) (B.ge B.y B.zero))
          (Z.disjunction (Z.zero B.x) (Z.zero B.y)))) /\
      not (P.check (B.le (B.mul B.x B.y) B.zero) (P.different_signs B.x B.y B.zero))) =
  assert_norm (not (P.check (B.le (B.mul B.x B.y) B.zero)
    (Z.disjunction (R.mk_eq_expr (B.ge B.x B.zero) (B.ge B.y B.zero))
      (Z.disjunction (Z.zero B.x) (Z.zero B.y)))));
  assert_norm (not (P.check (B.le (B.mul B.x B.y) B.zero) (P.different_signs B.x B.y B.zero)))
