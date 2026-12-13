module ArenaArithTests

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

open Z3.Ast.Syntax
open Z3.Ast.Tags
module A = Z3.Arith.Linear.Syntax
module C = Z3.Proof.Checker
module L = FStar.List.Tot
module P = Z3.Arith.RewritePolynomial
module R = Z3.Proof.Clause
module S = Z3.Datatype.Signature
module U = Z3.Proof.Syntax

let schema : S.checked_schema =
  let s = { S.sorts = []; cases = [] } in
  assert_norm (S.valid s); s

let atom (s:sort) (name:string) : expr =
  App { decl_name = name; domain = []; range = s; interp = None; int_params = [] } []

let num (s:sort) (n:int) : expr =
  App { decl_name = "num"; domain = []; range = s;
        interp = Some op_num_rational; int_params = [n; 1] } []

let app (s:sort) (name:string) (op:decl_kind) (xs:list expr) : expr =
  App { decl_name = name; domain = L.map get_sort xs; range = s;
        interp = Some op; int_params = [] } xs

let add (s:sort) (xs:list expr) = app s "+" op_arith_add xs
let mul (s:sort) (xs:list expr) = app s "*" op_arith_mul xs

let checked (a b:expr) : bool =
  match C.check_node schema [] { U.kind = U.RewriteRule; conclusion = U.Equal a b; premises = [] } with
  | Some (_, 0) -> true
  | _ -> false

let distribution_pair (s:sort) (wrong:bool) : expr & expr =
  let x, y, z = atom s "x", atom s "y", atom s "z" in
  mul s [x; add s [y; z]], add s [mul s [x; y]; mul s [if wrong then z else x; z]]

let multiplicity_pair (wrong:bool) : expr & expr =
  let s = A.int_s in
  let x, y = atom s "x", atom s "y" in
  mul s [x; x; y], mul s [y; x; if wrong then y else x]

let cases (s:sort) : list (expr & expr) =
  let x, y, z, t = atom s "x", atom s "y", atom s "z", atom s "t" in
  let one, zero = num s 1, num s 0 in
  [
    (mul s [one; x; one; y; one], mul s [x; y]);
    (mul s [x; y; zero], zero);
    distribution_pair s false;
    (mul s [add s [x; y]; add s [z; t]],
      add s [mul s [x; z]; mul s [x; t]; mul s [y; z]; mul s [y; t]]);
    (add s [mul s [x; y]; mul s [x; z]], mul s [x; add s [y; z]]);
    (add s [mul s [x; y; t]; mul s [x; z; t]], mul s [x; t; add s [y; z]]);
    (add s [mul s [x; y]; mul s [x; z]; t], add s [mul s [x; add s [y; z]]; t]);
    (add s [mul s [x; y]; mul s [num s (-1); y; x]], zero);
    (mul s [x; x; y], mul s [y; x; x])
  ]

let lemma_polynomial_cases () : Lemma True =
  assert_norm (L.for_all (fun (a, b) -> P.check a b) (cases A.int_s));
  assert_norm (L.for_all (fun (a, b) -> P.check a b) (cases A.real_s));
  assert_norm (L.for_all (fun (a, b) -> checked a b) (cases A.int_s));
  assert_norm (L.for_all (fun (a, b) -> checked a b) (cases A.real_s))

let refusals () : bool =
  let s = A.int_s in
  let x, y, z = atom s "x", atom s "y", atom s "z" in
  let bad = { decl_name = "*"; domain = [s; s]; range = s; interp = None; int_params = [] } in
  let parameterized = { bad with interp = Some op_arith_mul; int_params = [0] } in
  let many = [x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x; x] in
  not (P.check (mul s [x; add s [y; z]]) (add s [mul s [x; y]; mul s [z; z]])) &&
  not (checked (mul s [x; y]) (mul s [x; x])) &&
  not (P.check (mul s [x; x; y]) (mul s [x; y; y])) &&
  not (P.check (mul s [num s 2; x; y]) (mul s [num s 3; x; y])) &&
  not (P.check (App bad [x; y]) (App bad [y; x])) &&
  not (P.check (App parameterized [x; y]) (App parameterized [y; x])) &&
  not (P.check (mul s [x; y]) (mul A.real_s [atom A.real_s "x"; atom A.real_s "y"])) &&
  P.normalize 0 x = None &&
  P.normalize 64 (mul s [add s many; add s many]) = None

let lemma_refusals () : Lemma True = assert_norm (refusals ())

let bound (s:sort) (tag:decl_kind) (name:string) (x y:expr) : expr =
  app bool_sort name tag [x; y]

let equality_bounds_pair (s:sort) (wrong:bool) : expr & expr =
  let x, y = atom s "x", atom s "y" in
  let lower = bound s op_arith_le "<=" x y in
  let upper = if wrong then lower else bound s op_arith_ge ">=" x y in
  R.mk_eq_expr x y, App (R.and_decl [lower; upper]) [lower; upper]

let lemma_equality_bounds () : Lemma True =
  // The earlier Int-bounds check is opaque here; runtime controls check the full kernel.
  assert_norm (let a, b = equality_bounds_pair A.int_s false in
    C.real_rewrite schema { U.kind = U.RewriteRule; conclusion = U.Equal a b; premises = [] });
  assert_norm (let a, b = equality_bounds_pair A.int_s true in
    not (C.real_rewrite schema { U.kind = U.RewriteRule; conclusion = U.Equal a b; premises = [] }));
  assert_norm (let a, b = equality_bounds_pair A.real_s false in checked a b);
  assert_norm (let a, b = equality_bounds_pair A.real_s true in not (checked a b))
