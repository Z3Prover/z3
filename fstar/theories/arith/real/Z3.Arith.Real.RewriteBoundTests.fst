module Z3.Arith.Real.RewriteBoundTests

open Z3.Ast.Syntax
open Z3.Ast.Tags
module A = Z3.Arith.Linear.Syntax
module B = Z3.Arith.Real.RewriteBound
module R = Z3.Proof.Clause

let variable (s:sort) (name:string) : expr =
  App { decl_name = name; domain = []; range = s; interp = None; int_params = [] } []

let number (s:sort) (n:int) : expr =
  App { decl_name = "numeral"; domain = []; range = s;
        interp = Some op_num_rational; int_params = [n; 1] } []

let binary (s:sort) (name:string) (tag:decl_kind) (a b:expr) : expr =
  App { decl_name = name; domain = [get_sort a; get_sort b]; range = s;
        interp = Some tag; int_params = [] } [a; b]

let mul (a b:expr) : expr = binary (get_sort a) "*" op_arith_mul a b
let add (a b:expr) : expr = binary (get_sort a) "+" op_arith_add a b
let ge (a b:expr) : expr = binary bool_sort ">=" op_arith_ge a b
let gt (a b:expr) : expr = binary bool_sort ">" op_arith_gt a b
let le (a b:expr) : expr = binary bool_sort "<=" op_arith_le a b
let lt (a b:expr) : expr = binary bool_sort "<" op_arith_lt a b

let x = variable A.int_s "x"
let y = variable A.int_s "y"
let r = variable A.real_s "r"
let t = variable A.real_s "t"
let zero = number A.int_s 0
let minus_one = number A.int_s (-1)
let square = mul x x
let sum = add square (mul y y)
let real_sum = add (mul r r) (mul t t)

let squares_and_products ()
  : Lemma (B.check (ge square zero) R.true_expr /\
           B.check (ge (mul square (mul y y)) zero) R.true_expr) =
  assert_norm (B.check (ge square zero) R.true_expr);
  assert_norm (B.check (ge (mul square (mul y y)) zero) R.true_expr)

let nonnegative_sums ()
  : Lemma (B.check (ge sum minus_one) R.true_expr /\
           B.check (lt sum minus_one) R.false_expr /\
           B.check (R.mk_eq_expr sum minus_one) R.false_expr) =
  assert_norm (B.check (ge sum minus_one) R.true_expr);
  assert_norm (B.check (lt sum minus_one) R.false_expr);
  assert_norm (B.check (R.mk_eq_expr sum minus_one) R.false_expr)

let real_strict_bound ()
  : Lemma (B.check (gt real_sum (number A.real_s (-1))) R.true_expr) =
  assert_norm (B.check (gt real_sum (number A.real_s (-1))) R.true_expr)

let nonpositive_dual ()
  : Lemma (B.check (le (B.difference zero sum) zero) R.true_expr /\
           B.check (gt (B.difference zero sum) zero) R.false_expr) =
  assert_norm (B.check (le (B.difference zero sum) zero) R.true_expr);
  assert_norm (B.check (gt (B.difference zero sum) zero) R.false_expr)

let zero_coefficient ()
  : Lemma (B.check (ge (mul zero x) zero) R.true_expr) =
  assert_norm (B.check (ge (mul zero x) zero) R.true_expr)

let strict_square_is_not_universal ()
  : Lemma (not (B.check (gt square zero) R.true_expr) /\
           not (B.check (gt square zero) R.false_expr)) =
  assert_norm (not (B.check (gt square zero) R.true_expr));
  assert_norm (not (B.check (gt square zero) R.false_expr))

let odd_product_is_not_nonnegative ()
  : Lemma (not (B.check (ge (mul square x) zero) R.true_expr)) =
  assert_norm (not (B.check (ge (mul square x) zero) R.true_expr))

let wrong_truth_value ()
  : Lemma (not (B.check (ge square zero) R.false_expr) /\
           not (B.check (lt sum minus_one) R.true_expr)) =
  assert_norm (not (B.check (ge square zero) R.false_expr));
  assert_norm (not (B.check (lt sum minus_one) R.true_expr))

let malformed_square (name:string) (tag:option decl_kind) (parameters:list int) : expr =
  App { decl_name = name; domain = [A.int_s; A.int_s]; range = A.int_s;
        interp = tag; int_params = parameters } [x; x]

let malformed_metadata ()
  : Lemma (not (B.check (ge (malformed_square "*" None []) zero) R.true_expr) /\
           not (B.check (ge (malformed_square "opaque" (Some op_arith_mul) []) zero) R.true_expr) /\
           not (B.check (ge (malformed_square "*" (Some op_arith_mul) [1]) zero) R.true_expr) /\
           not (B.check (ge (variable (BaseSort "Int") "fake") zero) R.true_expr)) =
  assert_norm (not (B.check (ge (malformed_square "*" None []) zero) R.true_expr));
  assert_norm (not (B.check (ge (malformed_square "opaque" (Some op_arith_mul) []) zero) R.true_expr));
  assert_norm (not (B.check (ge (malformed_square "*" (Some op_arith_mul) [1]) zero) R.true_expr));
  assert_norm (not (B.check (ge (variable (BaseSort "Int") "fake") zero) R.true_expr))
