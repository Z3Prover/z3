module Z3.Arith.Real.RewriteZeroTests

open Z3.Ast.Syntax
open Z3.Ast.Tags
module A = Z3.Arith.Linear.Syntax
module B = Z3.Arith.Real.RewriteBoundTests
module P = Z3.Arith.Real.RewriteZero
module R = Z3.Proof.Clause

let zero (x:expr) : expr = R.mk_eq_expr x (B.number (get_sort x) 0)
let conjunction (a b:expr) : expr = B.binary bool_sort "and" op_and a b
let disjunction (a b:expr) : expr = B.binary bool_sort "or" op_or a b

let integer_squares ()
  : Lemma (P.check (zero B.sum) (conjunction (zero B.x) (zero B.y)) /\
           P.check (B.le B.sum B.zero) (conjunction (zero B.x) (zero B.y))) =
  assert_norm (P.check (zero B.sum) (conjunction (zero B.x) (zero B.y)));
  assert_norm (P.check (B.le B.sum B.zero) (conjunction (zero B.x) (zero B.y)))

let real_squares ()
  : Lemma (P.check (zero B.real_sum) (conjunction (zero B.r) (zero B.t))) =
  assert_norm (P.check (zero B.real_sum) (conjunction (zero B.r) (zero B.t)))

let products ()
  : Lemma (P.check (zero (B.mul B.x B.y)) (disjunction (zero B.x) (zero B.y)) /\
           P.check (zero (B.mul B.t B.r)) (disjunction (zero B.r) (zero B.t))) =
  assert_norm (P.check (zero (B.mul B.x B.y)) (disjunction (zero B.x) (zero B.y)));
  assert_norm (P.check (zero (B.mul B.t B.r)) (disjunction (zero B.r) (zero B.t)))

let factored_product ()
  : Lemma (P.check (zero (B.add (B.mul B.x B.y) (B.mul B.x B.x)))
             (disjunction (zero B.x) (zero (B.add B.y B.x)))) =
  assert_norm (P.check (zero (B.add (B.mul B.x B.y) (B.mul B.x B.x)))
    (disjunction (zero B.x) (zero (B.add B.y B.x))))

let changed_connector_and_bound ()
  : Lemma (not (P.check (zero B.sum) (disjunction (zero B.x) (zero B.y))) /\
           not (P.check (zero (B.mul B.x B.y)) (conjunction (zero B.x) (zero B.y))) /\
           not (P.check (B.lt B.sum B.zero) (conjunction (zero B.x) (zero B.y))) /\
           not (P.check (R.mk_eq_expr B.sum B.minus_one) (conjunction (zero B.x) (zero B.y)))) =
  assert_norm (not (P.check (zero B.sum) (disjunction (zero B.x) (zero B.y))));
  assert_norm (not (P.check (zero (B.mul B.x B.y)) (conjunction (zero B.x) (zero B.y))));
  assert_norm (not (P.check (B.lt B.sum B.zero) (conjunction (zero B.x) (zero B.y))));
  assert_norm (not (P.check (R.mk_eq_expr B.sum B.minus_one) (conjunction (zero B.x) (zero B.y))))

let changed_factors_and_metadata ()
  : Lemma (not (P.check (zero (B.mul B.x B.x)) (disjunction (zero B.x) (zero B.y))) /\
           not (P.check (zero (B.malformed_square "*" None []))
                  (disjunction (zero B.x) (zero B.x))) /\
           not (P.check (zero (B.malformed_square "*" (Some op_arith_mul) [1]))
                  (disjunction (zero B.x) (zero B.x)))) =
  assert_norm (not (P.check (zero (B.mul B.x B.x)) (disjunction (zero B.x) (zero B.y))));
  assert_norm (not (P.check (zero (B.malformed_square "*" None []))
    (disjunction (zero B.x) (zero B.x))));
  assert_norm (not (P.check (zero (B.malformed_square "*" (Some op_arith_mul) [1]))
    (disjunction (zero B.x) (zero B.x))))
