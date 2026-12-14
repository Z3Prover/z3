module Z3.Arith.Real.RewriteFloorPredicateTests

open Z3.Ast.Syntax
open Z3.Ast.Tags
module A = Z3.Arith.Linear.Syntax
module B = Z3.Arith.Real.RewriteBoundTests
module P = Z3.Arith.Real.RewriteFloorPredicate
module R = Z3.Proof.Clause
module RL = Z3.Arith.Real.Semantics

let floor = App RL.to_int_decl [B.r]
let two = B.number A.int_s 2
let real_two = B.number A.real_s 2
let real_three = B.number A.real_s 3

let conjunction (a b:expr) : expr =
  App { decl_name = "and"; domain = [bool_sort; bool_sort]; range = bool_sort;
        interp = Some op_and; int_params = [] } [a; b]

let comparison_bounds ()
  : Lemma (P.check (B.le floor two) (B.lt B.r real_three) /\
           P.check (B.ge floor two) (B.ge B.r real_two) /\
           P.check (B.lt floor two) (B.lt B.r real_two) /\
           P.check (B.gt floor two) (B.ge B.r real_three)) =
  assert_norm (P.check (B.le floor two) (B.lt B.r real_three));
  assert_norm (P.check (B.ge floor two) (B.ge B.r real_two));
  assert_norm (P.check (B.lt floor two) (B.lt B.r real_two));
  assert_norm (P.check (B.gt floor two) (B.ge B.r real_three))

let equality_interval ()
  : Lemma (P.check (R.mk_eq_expr floor two)
             (conjunction (B.ge B.r real_two) (B.lt B.r real_three)) /\
           P.check (R.mk_eq_expr floor two)
             (conjunction (B.le real_two B.r) (B.gt real_three B.r))) =
  assert_norm (P.check (R.mk_eq_expr floor two)
    (conjunction (B.ge B.r real_two) (B.lt B.r real_three)));
  assert_norm (P.check (R.mk_eq_expr floor two)
    (conjunction (B.le real_two B.r) (B.gt real_three B.r)))

let negative_boundary ()
  : Lemma (P.check (B.le floor (B.number A.int_s (-2)))
             (B.lt B.r (B.number A.real_s (-1)))) =
  assert_norm (P.check (B.le floor (B.number A.int_s (-2)))
    (B.lt B.r (B.number A.real_s (-1))))

let wrong_strictness_and_offset ()
  : Lemma (not (P.check (B.le floor two) (B.le B.r real_three)) /\
           not (P.check (B.ge floor two) (B.gt B.r real_two)) /\
           not (P.check (B.le floor two) (B.lt B.r real_two)) /\
           not (P.check (R.mk_eq_expr floor two)
             (conjunction (B.gt B.r real_two) (B.lt B.r real_three)))) =
  assert_norm (not (P.check (B.le floor two) (B.le B.r real_three)));
  assert_norm (not (P.check (B.ge floor two) (B.gt B.r real_two)));
  assert_norm (not (P.check (B.le floor two) (B.lt B.r real_two)));
  assert_norm (not (P.check (R.mk_eq_expr floor two)
    (conjunction (B.gt B.r real_two) (B.lt B.r real_three))))

let malformed_cast ()
  : Lemma (not (P.check (B.le (App { RL.to_int_decl with interp = None } [B.r]) two)
             (B.lt B.r real_three)) /\
           not (P.check (B.le (App { RL.to_int_decl with int_params = [1] } [B.r]) two)
             (B.lt B.r real_three))) =
  assert_norm (not (P.check (B.le (App { RL.to_int_decl with interp = None } [B.r]) two)
    (B.lt B.r real_three)));
  assert_norm (not (P.check (B.le (App { RL.to_int_decl with int_params = [1] } [B.r]) two)
    (B.lt B.r real_three)))
