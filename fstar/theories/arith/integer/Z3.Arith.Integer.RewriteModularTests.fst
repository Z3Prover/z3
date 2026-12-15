module Z3.Arith.Integer.RewriteModularTests

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

open Z3.Ast.Syntax
open Z3.Ast.Tags
module A = Z3.Arith.Linear.Syntax
module D = Z3.Arith.Integer.DivisionSoundness
module L = FStar.List.Tot
module R = Z3.Arith.Integer.RewriteModular
module T = Z3.Semantics.Core

let variable (name:string) : expr =
  App { decl_name = name; domain = []; range = A.int_s; interp = None; int_params = [] } []
let num (n:int) : expr =
  App { decl_name = "numeral"; domain = []; range = A.int_s;
        interp = Some op_num_rational; int_params = [n; 1] } []
let binary (product:bool) (x y:expr) : expr =
  App { decl_name = (if product then "*" else "+"); domain = [A.int_s; A.int_s];
        range = A.int_s; int_params = [];
        interp = Some (if product then op_mul else op_plus) } [x; y]
let modulo (x d:expr) : expr = App D.remainder_decl [x; d]
let x, y = variable "x", variable "y"
let source = binary false (binary true (num 7) x) (num 8)
let reduced = binary false (binary true (num 2) x) (num 3)

let lemma_cases () : Lemma True =
  assert_norm (R.check (modulo source (num 5)) (modulo reduced (num 5)));
  assert_norm (R.check (modulo source (num (-5))) (modulo reduced (num (-5))));
  assert_norm (R.check (modulo (binary false x (binary true (num 4) y)) y) (modulo x y));
  assert_norm (R.check (modulo x (binary true (num (-1)) y)) (modulo x y));
  assert_norm (R.check (modulo (binary false x (binary true (num 0) y)) (num 0))
                      (modulo x (num 0)))

let lemma_refusals () : Lemma True =
  assert_norm (not (R.check (modulo source (num 5)) (modulo reduced (num 3))));
  assert_norm (not (R.check (modulo source (num 5))
    (modulo (binary false (binary true (num 3) x) (num 3)) (num 5))));
  assert_norm (not (R.check (modulo source (num 5))
    (modulo (binary false (binary true (num 2) x) (num 2)) (num 5))));
  assert_norm (not (R.check (modulo (binary false x (num 1)) (num 0)) (modulo x (num 0))));
  assert_norm (not (R.check (modulo x (binary true (num (-2)) y)) (modulo x y)));
  assert_norm (not (R.check (App { D.remainder_decl with interp = None } [source; num 5])
    (modulo reduced (num 5))))

let congruence_pair (index:nat) : expr & expr =
  let plus = binary false in
  let times = binary true in
  let c = App { decl_name = "c"; domain = []; range = bool_sort;
                interp = None; int_params = [] } [] in
  let choose guard yes no = App (T.ite_decl A.int_s) [guard; yes; no] in
  let d = num (if index = 1 then -5 else 5) in
  let source = modulo (plus (modulo x d) y) d in
  let reduced = modulo (plus x y) d in
  match index with
  | 0 | 1 -> source, reduced
  | 2 -> modulo (times (modulo x d) y) d, modulo (times x y) d
  | 3 -> modulo (plus y (modulo x d)) d, modulo (plus y x) d
  | 4 -> modulo (times (num 2) x) (num 6), times (num 2) (modulo x (num 3))
  | 5 -> modulo (times (num 2) x) (num (-6)), times (num 2) (modulo x (num (-3)))
  | 6 | 7 ->
    let a, b = if index = 6 then num 3, num 5 else num 0, num (-3) in
    modulo x (choose c a b), choose c (modulo x a) (modulo x b)
  | 8 -> modulo (plus (modulo x (num 3)) y) d, reduced
  | 9 -> modulo (plus (modulo x (num 0)) y) (num 0), modulo (plus x y) (num 0)
  | 10 -> modulo (times (num 2) x) (num 6), times (num 2) (modulo x (num 2))
  | 11 -> modulo (times (num 2) x) (num 6), times (num 3) (modulo x (num 3))
  | 12 -> modulo (times (num 0) x) (num 0), times (num 0) (modulo x (num 0))
  | 13 -> modulo x (choose c (num 3) (num 5)),
          choose c (modulo x (num 5)) (modulo x (num 3))
  | 14 ->
    let other = App { decl_name = "other"; domain = []; range = bool_sort;
                      interp = None; int_params = [] } [] in
    modulo x (choose c (num 3) (num 5)),
    choose other (modulo x (num 3)) (modulo x (num 5))
  | 16 -> modulo (times y (modulo x d)) d, modulo (times y x) d
  | _ ->
    let bad = { decl_name = "+"; domain = [A.int_s; A.int_s]; range = A.int_s;
                interp = Some op_plus; int_params = [1] } in
    modulo (App bad [modulo x d; y]) d, reduced

let lemma_congruence_cases () : Lemma True =
  assert_norm (L.for_all (fun index -> let a, b = congruence_pair index in R.check a b)
    [0; 1; 2; 3; 4; 5; 6; 7; 16]);
  assert_norm (L.for_all (fun index -> let a, b = congruence_pair index in not (R.check a b))
    [8; 9; 10; 11; 12; 13; 14; 15])

let equality a b = App (Z3.Proof.Clause.eq_decl A.int_s) [a; b]
let inverse_source = equality (modulo (binary true (num 3) x) (num 5)) (num 1)
let inverse_target = equality (modulo x (num 5)) (num 2)

let lemma_inverse_cases () : Lemma True =
  assert_norm (R.check inverse_source inverse_target);
  assert_norm (R.check inverse_target inverse_source);
  assert_norm (R.check
    (equality (modulo (binary true (num 3) x) (num (-5))) (num 1))
    (equality (modulo x (num (-5))) (num 2)));
  assert_norm (not (R.check
    (equality (modulo (binary true (num 2) x) (num 6)) (num 2))
    (equality (modulo x (num 6)) (num 1))));
  assert_norm (not (R.check inverse_source (equality (modulo x (num 5)) (num 3))))
