module Z3.Proof.ValueIteTests

open Z3.Ast.Syntax
module C = Z3.Proof.ValueIte
module R = Z3.Proof.Clause
module T = Z3.Semantics.Core
module N = Z3.Proof.DistinctRewriteTests
module L = FStar.List.Tot

let c = N.term bool_sort "value-ite.c"
let p = N.term bool_sort "value-ite.p"
let ite (c a b:expr) : expr = App (T.ite_decl (get_sort a)) [c; a; b]
let conjunction (args:list expr) : expr = App (R.and_decl args) args
let disjunction (args:list expr) : expr = App (R.or_decl args) args
let source = R.mk_eq_expr (ite c (N.number 1) (N.number 2))
                         (ite p (N.number 1) (N.number 3))
let target = conjunction [
  disjunction [c; p]; disjunction [p; R.mk_not_expr c]; disjunction [c; R.mk_not_expr p]
]
let guarded (first:expr) = conjunction [
  disjunction [c; p; first];
  disjunction [R.mk_not_expr c; R.mk_not_expr p; R.mk_eq_expr (N.number 1) (N.number 1)];
  disjunction [R.mk_not_expr c; p; R.mk_eq_expr (N.number 1) (N.number 3)];
  disjunction [c; R.mk_not_expr p; R.mk_eq_expr (N.number 2) (N.number 1)]
]
let expanded = guarded (R.mk_eq_expr (N.number 2) (N.number 3))
let carrier = BaseSort "value-ite.carrier"
let u = N.term carrier "value-ite.u"
let v = N.term carrier "value-ite.v"
let changed_choice = App { T.ite_decl N.int_sort with int_params = [1] }
  [c; N.number 1; N.number 2]

let cases : list (expr & expr) = [
  (source, target);
  (target, source);
  (source, conjunction [c; p]);
  (source, conjunction [R.mk_not_expr c; p]);
  (R.mk_eq_expr (ite c (N.number 1) (N.number 2)) (N.number 1), c);
  (R.mk_eq_expr (N.number 1) (ite c (N.number 1) (N.number 2)), c);
  (R.mk_eq_expr (ite c (N.number 1) (N.number 2)) (N.number 3), R.false_expr);
  (R.mk_eq_expr (ite c u v) u, disjunction [c; R.mk_eq_expr v u]);
  (R.mk_eq_expr (ite c u v) u, c);
  (R.mk_eq_expr changed_choice (N.number 1), c);
  (App { R.eq_decl N.int_sort with interp = None }
    [ite c (N.number 1) (N.number 2); N.number 1], c);
  (source, R.true_expr);
  (source, expanded);
  (source, guarded (R.mk_eq_expr (N.number 2) (N.number 2)));
  (R.mk_not_expr source, R.mk_not_expr expanded)
]

let expected : list bool = [
  true; true; true; false; true; true; true; true; false; false; false; false;
  true; false; true
]

let rec checks (pairs:list (expr & expr)) (results:list bool)
  : Tot bool (decreases pairs) =
  match pairs, results with
  | [], [] -> true
  | (a, b) :: rest, v :: tail -> C.check a b = v && checks rest tail
  | _, _ -> false

let lemma_cases () : Lemma True = assert_norm (checks cases expected)
let cases_length () : Lemma (L.length cases == 15) = assert_norm (L.length cases == 15)
