module Z3.Arith.Integer.RewriteDivisionTests

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

open Z3.Ast.Syntax
open Z3.Ast.Tags
module A = Z3.Arith.Linear.Syntax
module D = Z3.Arith.Integer.DivisionSoundness
module R = Z3.Arith.Integer.RewriteDivision

let x : expr =
  App { decl_name = "x"; domain = []; range = A.int_s; interp = None; int_params = [] } []
let num (n:int) : expr =
  App { decl_name = "num"; domain = []; range = A.int_s;
        interp = Some op_num_rational; int_params = [n; 1] } []
let quot (a:expr) (k:int) = App D.quotient_decl [a; num k]
let modulo (a:expr) (k:int) = App D.remainder_decl [a; num k]
let signed_remainder (a:expr) (k:int) = App D.signed_remainder_decl [a; num k]

let divisible_decl = Z3.Arith.Integer.Semantics.divisible_decl 3
let divisible_target = Z3.Proof.Clause.mk_eq_expr (modulo x 3) (num 0)

let lemma_indexed_divisibility () : Lemma True =
  assert_norm (R.check (App divisible_decl [x]) divisible_target);
  assert_norm (R.check divisible_target (App divisible_decl [x]));
  assert_norm (not (R.check (App { divisible_decl with int_params = [0] } [x]) divisible_target));
  assert_norm (not (R.check (App { divisible_decl with int_params = [-3] } [x]) divisible_target));
  assert_norm (not (R.check (App { divisible_decl with int_params = [] } [x]) divisible_target));
  assert_norm (not (R.check (App { divisible_decl with int_params = [3; 3] } [x]) divisible_target));
  assert_norm (not (R.check (App { divisible_decl with interp = None } [x]) divisible_target));
  assert_norm (not (R.check (App divisible_decl [x])
    (Z3.Proof.Clause.mk_eq_expr (modulo x 4) (num 0))))

let lemma_signed_remainder_numerals () : Lemma True =
  assert_norm (R.check (signed_remainder (num 7) 3) (num 1));
  assert_norm (R.check (signed_remainder (num (-7)) 3) (num 2));
  assert_norm (R.check (signed_remainder (num 7) (-3)) (num (-1)));
  assert_norm (R.check (signed_remainder (num (-7)) (-3)) (num (-2)))

let signed_remainder_negative : expr =
  App {
    decl_name = "*"; domain = [A.int_s; A.int_s]; range = A.int_s;
    interp = Some op_mul; int_params = [];
  } [num (-1); modulo x (-3)]

let unary_minus : func_decl = {
  decl_name = "-"; domain = [A.int_s]; range = A.int_s;
  interp = Some op_arith_sub; int_params = [];
}

let lemma_signed_remainder_unary () : Lemma True =
  assert_norm (R.check (signed_remainder x (-3)) (App unary_minus [modulo x (-3)]));
  assert_norm (not (R.check (signed_remainder x (-3))
    (App { unary_minus with interp = None } [modulo x (-3)])));
  assert_norm (not (R.check (signed_remainder x (-3))
    (App { unary_minus with int_params = [1] } [modulo x (-3)])))

let lemma_signed_remainder_symbolic () : Lemma True =
  assert_norm (R.check (signed_remainder x 1) (num 0));
  assert_norm (R.check (signed_remainder x (-1)) (num 0));
  assert_norm (R.check (signed_remainder x 3) (modulo x 3));
  assert_norm (R.check signed_remainder_negative (signed_remainder x (-3)));
  assert_norm (not (R.check (signed_remainder x (-3)) (modulo x (-3))));
  assert_norm (not (R.check (signed_remainder (num (-7)) (-3)) (num 2)));
  assert_norm (not (R.check (signed_remainder x 0) (num 0)));
  assert_norm (R.check (signed_remainder x 0) (modulo x 0))

let lemma_numeral_cases () : Lemma True =
  assert_norm (R.check (quot (num 7) 3) (num 2));
  assert_norm (R.check (quot (num (-7)) 3) (num (-3)));
  assert_norm (R.check (quot (num 7) (-3)) (num (-2)));
  assert_norm (R.check (quot (num (-7)) (-3)) (num 3));
  assert_norm (R.check (modulo (num 7) 3) (num 1));
  assert_norm (R.check (modulo (num (-7)) 3) (num 2));
  assert_norm (R.check (modulo (num 7) (-3)) (num 1));
  assert_norm (R.check (modulo (num (-7)) (-3)) (num 2))

let negative : expr =
  App { decl_name = "*"; domain = [A.int_s; A.int_s]; range = A.int_s;
        interp = Some op_arith_mul; int_params = [] } [num (-1); x]

let lemma_symbolic_cases () : Lemma True =
  assert_norm (R.check (quot x 1) x);
  assert_norm (R.check x (quot x 1));
  assert_norm (R.check (quot x (-1)) negative);
  assert_norm (R.check (modulo x 1) (num 0));
  assert_norm (R.check (modulo x (-1)) (num 0));
  assert_norm (R.check (modulo (modulo x 3) 3) (modulo x 3));
  assert_norm (R.check (modulo (modulo x (-3)) (-3)) (modulo x (-3)))

let refusals () : bool =
  let fake = { D.quotient_decl with interp = None } in
  let parameterized = { D.quotient_decl with int_params = [1] } in
  let rem = { D.remainder_decl with decl_name = "rem" } in
  let real_zero = App { decl_name = "num"; domain = []; range = A.real_s;
                        interp = Some op_num_rational; int_params = [0; 1] } [] in
  not (R.check (quot (num 7) 3) (num 3)) &&
  not (R.check (modulo (num 7) 3) (num 2)) &&
  not (R.check (quot x (-1)) x) &&
  not (R.check (quot x 0) (num 0)) &&
  not (R.check (modulo x 0) (num 0)) &&
  not (R.check (modulo (modulo x 3) (-3)) (modulo x 3)) &&
  not (R.check (App fake [x; num 1]) x) &&
  not (R.check (App parameterized [x; num 1]) x) &&
  not (R.check (App rem [x; num 1]) (num 0)) &&
  not (R.check (modulo x 1) real_zero)

let lemma_refusals () : Lemma True = assert_norm (refusals ())

let choose (guard yes no:expr) : expr =
  App (Z3.Semantics.Core.ite_decl A.int_s) [guard; yes; no]

let self_target (f:func_decl) : expr =
  choose (Z3.Proof.Clause.mk_eq_expr x (num 0)) (App f [num 0; num 0])
    (num (if f = D.quotient_decl then 1 else 0))

let idempotent_target : expr =
  choose (Z3.Proof.Clause.mk_eq_expr x (num 0))
    (App D.remainder_decl [App D.remainder_decl [x; num 0]; num 0])
    (App D.remainder_decl [x; x])

let lemma_guarded_cases () : Lemma True =
  assert_norm (R.check (App D.quotient_decl [x; x]) (self_target D.quotient_decl));
  assert_norm (R.check (App D.remainder_decl [x; x]) (self_target D.remainder_decl));
  assert_norm (R.check (App D.remainder_decl [App D.remainder_decl [x; x]; x])
    idempotent_target);
  assert_norm (not (R.check (App D.quotient_decl [x; x]) (num 1)));
  assert_norm (not (R.check (App D.remainder_decl [x; x]) (num 0)));
  assert_norm (not (R.check (App D.remainder_decl [App D.remainder_decl [x; x]; x])
    (App D.remainder_decl [x; x])))

let range_pair (index:nat) : expr & expr =
  let k = if index = 1 || index = 6 then -5 else if index = 4 then 0 else 5 in
  let bound = if index = 2 then 6 else if index = 5 then 4 else if index = 6 then -5 else 5 in
  let f =
    if index = 7 then { D.remainder_decl with interp = None }
    else if index = 8 then { D.remainder_decl with int_params = [1] }
    else if index = 9 then { D.remainder_decl with decl_name = "rem" }
    else D.remainder_decl in
  let term = if index = 3 then modulo x 7 else x in
  let less = {
    decl_name = "<"; domain = [A.int_s; A.int_s]; range = bool_sort;
    interp = Some op_arith_lt; int_params = [];
  } in
  let less = if index = 11 then { less with interp = None } else less in
  App less [App f [term; num k]; num bound],
  (if index = 10 then Z3.Proof.Clause.false_expr else Z3.Proof.Clause.true_expr)

let lemma_range_cases () : Lemma True =
  assert_norm (FStar.List.Tot.for_all (fun index -> let a, b = range_pair index in R.check a b)
    [0; 1; 2; 3]);
  assert_norm (FStar.List.Tot.for_all (fun index -> let a, b = range_pair index in not (R.check a b))
    [4; 5; 6; 7; 8; 9; 10; 11])
