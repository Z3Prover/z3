module ArenaArithTests

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

open Z3.Ast.Syntax
open Z3.Ast.Tags
module A = Z3.Arith.Linear.Syntax
module C = Z3.Proof.Checker
module D = Z3.Document.Syntax
module I = Z3.Arith.Integer.RewriteDivisionTests
module ID = Z3.Arith.Integer.DivisionSoundness
module L = FStar.List.Tot
module P = Z3.Arith.RewritePolynomial
module PW = Z3.Arith.Integer.RewritePowerChoice
module R = Z3.Proof.Clause
module RL = Z3.Arith.Real.Semantics
module RC = Z3.Arith.Real.RewriteCast
module S = Z3.Datatype.Signature
module T = Z3.Semantics.Core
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

let isolation_pair (s:sort) (wrong:bool) : expr & expr =
  let x, y = atom s "isolate_x", atom s "isolate_y" in
  let product = app s "*" (if s = A.int_s then op_mul else op_arith_mul)
    [num s (-1); x] in
  let sum = app s "+" (if s = A.int_s then op_plus else op_arith_add) [product; y] in
  R.mk_eq_expr sum (num s 0),
  R.mk_eq_expr x (if wrong then add s [y; num s 1] else y)

let scaled_isolation_pair (wrong:bool) : expr & expr =
  let s = A.real_s in
  let x, y = atom s "isolate_x", atom s "isolate_y" in
  let fraction : expr =
    App { decl_name = "num"; domain = []; range = s;
          interp = Some op_num_rational; int_params = [3; 2] } [] in
  let negative : expr =
    App { decl_name = "num"; domain = []; range = s;
          interp = Some op_num_rational; int_params = [if wrong then 3 else -3; 2] } [] in
  R.mk_eq_expr (add s [mul s [num s 2; x]; mul s [num s 3; y]]) (num s 3),
  R.mk_eq_expr x (add s [fraction; mul s [negative; y]])

let lemma_equality_isolation () : Lemma True =
  assert_norm (let a, b = isolation_pair A.int_s false in checked a b);
  assert_norm (let a, b = isolation_pair A.real_s false in checked a b);
  assert_norm (let a, b = scaled_isolation_pair false in checked a b);
  assert_norm (let a, b = isolation_pair A.int_s true in not (checked a b));
  assert_norm (let a, b = isolation_pair A.real_s true in not (checked a b));
  assert_norm (let a, b = scaled_isolation_pair true in not (checked a b))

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

let division_pair (index:nat) : expr & expr =
  match index with
  | 0 -> I.quot (I.num 7) (-3), I.num (-2)
  | 1 -> I.quot (I.num 7) (-3), I.num (-3)
  | 2 -> I.modulo (I.num (-7)) (-3), I.num 2
  | 3 -> I.modulo (I.num (-7)) (-3), I.num 1
  | 4 -> I.quot I.x 1, I.x
  | 5 -> I.quot I.x (-1), I.negative
  | 6 -> I.quot I.x (-1), I.x
  | 7 -> I.modulo I.x (-1), I.num 0
  | 8 -> I.modulo (I.modulo I.x 3) 3, I.modulo I.x 3
  | 9 -> I.modulo (I.modulo I.x (-3)) (-3), I.modulo I.x (-3)
  | 10 -> I.modulo (I.modulo I.x 5) 3, I.modulo I.x 5
  | 11 -> I.quot I.x 0, I.num 0
  | 12 -> I.modulo I.x 0, I.num 0
  | 13 -> App { ID.quotient_decl with interp = None } [I.x; I.num 1], I.x
  | 14 -> App { ID.quotient_decl with int_params = [1] } [I.x; I.num 1], I.x
  | _ -> App { ID.remainder_decl with decl_name = "rem" } [I.x; I.num 1], I.num 0

let division_routes () : bool =
  L.for_all (fun index ->
    let a, b = division_pair index in
    let expected = index = 0 || index = 2 || index = 4 || index = 5 ||
                   index = 7 || index = 8 || index = 9 in
    let node = { U.kind = U.RewriteRule; conclusion = U.Equal a b; premises = [] } in
    C.division_order node = expected &&
    C.division_order_entry { D.rule = U.RewriteRule; formula = R.mk_eq_expr a b;
                             premise_ids = [] } = expected)
    [0; 1; 2; 3; 4; 5; 6; 7; 8; 9; 10; 11; 12; 13; 14; 15]

let lemma_division_routes () : Lemma True =
  assert_norm (division_routes ());
  assert_norm (not (C.division_order {
    U.kind = U.RewriteRule; conclusion = U.Equal (I.quot I.x 1) I.x;
    premises = [{ U.conclusion = U.Holds R.true_expr; hypotheses = [] }]
  }));
  assert_norm (not (C.division_order {
    U.kind = U.Unverified "th-lemma"; conclusion = U.Equal (I.quot I.x 1) I.x;
    premises = []
  }))

let coercion_pair (variant:nat) : expr & expr =
  let x, y, z = atom A.int_s "x", atom A.int_s "y", atom A.int_s "z" in
  let cast (a:expr) = App RL.to_real_decl [a] in
  let source = mul A.int_s [x; y] in
  let f = if variant = 2 then { RL.to_real_decl with interp = None }
          else if variant = 3 then { RL.to_real_decl with int_params = [1] }
          else RL.to_real_decl in
  App f [source], mul A.real_s [cast x; cast (if variant = 1 then z else y)]

let lemma_polynomial_coercions () : Lemma True =
  assert_norm (let a, b = coercion_pair 0 in checked a b);
  assert_norm (let a, b = coercion_pair 1 in not (checked a b));
  assert_norm (let a, b = coercion_pair 2 in not (P.check a b));
  assert_norm (let a, b = coercion_pair 3 in not (P.check a b));
  assert_norm (let r = atom A.real_s "r" in
    P.check (App { RL.to_real_decl with domain = [A.real_s] } [r]) r)

let cast_metadata_refusals (f:func_decl) : bool =
  L.for_all (fun g -> RL.Other? (RL.classify g)) [
    { f with interp = None };
    { f with int_params = [1] };
    { f with decl_name = "opaque-cast" };
    { f with domain = [BaseSort "Real"] };
    { f with domain = [A.real_s; A.real_s] };
    { f with range = A.real_s }
  ]

let lemma_cast_metadata () : Lemma True =
  assert_norm (RL.classify RL.to_int_decl == RL.ToInt);
  assert_norm (RL.classify RL.is_int_decl == RL.IsInt);
  assert_norm (cast_metadata_refusals RL.to_int_decl);
  assert_norm (cast_metadata_refusals RL.is_int_decl);
  assert_norm (RL.Other? (RL.classify { RL.to_int_decl with interp = Some op_is_int }));
  assert_norm (RL.Other? (RL.classify { RL.is_int_decl with interp = Some op_to_int }))

let cast_pair (variant:nat) : expr & expr =
  let x, y = atom A.int_s "x", atom A.int_s "y" in
  let r, q = atom A.real_s "r", atom A.real_s "q" in
  let tx, ty = RC.to_real x, RC.to_real y in
  let rational n d = App (RL.real_numeral_decl n d) [] in
  let is_int e = App RL.is_int_decl [e] in
  match variant with
  | 0 -> RC.to_int (rational (-7) 2), num A.int_s (-4)
  | 1 -> RC.to_int (rational (-7) 2), num A.int_s (-3)
  | 2 -> RC.to_int tx, x
  | 3 -> RC.to_int tx, y
  | 4 -> RC.to_int (mul A.real_s [tx; ty]), mul A.int_s [RC.to_int tx; RC.to_int ty]
  | 5 -> RC.to_int (mul A.real_s [r; q]), mul A.int_s [RC.to_int r; RC.to_int q]
  | 6 -> RC.to_int (add A.real_s [tx; r]), add A.int_s [RC.to_int tx; RC.to_int r]
  | 7 -> RC.to_int (add A.real_s [r; q]), add A.int_s [RC.to_int r; RC.to_int q]
  | 8 -> is_int (rational 3 2), R.false_expr
  | 9 -> is_int (rational 3 2), R.true_expr
  | 10 -> is_int (rational (-4) 2), R.true_expr
  | 11 -> is_int (mul A.real_s [app A.real_s "-" op_arith_sub [tx]; ty]), R.true_expr
  | 12 -> is_int r, RC.integrality_definition r
  | 13 -> is_int r, R.true_expr
  | 14 -> App { RL.to_int_decl with interp = None } [tx], x
  | 15 -> App { RL.to_int_decl with int_params = [1] } [tx], x
  | 16 -> App { RL.is_int_decl with interp = None } [tx], R.true_expr
  | 17 -> App { RL.is_int_decl with int_params = [1] } [tx], R.true_expr
  | 18 -> App { RL.to_int_decl with decl_name = "opaque-cast" } [tx], x
  | 19 ->
    let fake = BaseSort "Real" in
    App { RL.is_int_decl with domain = [fake] } [atom fake "r"], R.true_expr
  | 20 -> App { RL.is_int_decl with decl_name = "opaque-cast" } [tx], R.true_expr
  | 21 -> RC.to_int (add A.real_s [tx; r]), add A.int_s [x; RC.to_int r]
  | 22 -> RC.to_int (add A.real_s [tx; r]), add A.int_s [x; num A.int_s 1; RC.to_int r]
  | _ -> RC.to_int (mul A.real_s [tx; r]), mul A.int_s [RC.to_int tx; RC.to_int r]

let lemma_cast_cases () : Lemma True =
  assert_norm (L.for_all (fun index ->
    let a, b = cast_pair index in checked a b)
    [0; 2; 4; 6; 8; 10; 11; 12; 21]);
  assert_norm (L.for_all (fun index ->
    let a, b = cast_pair index in not (checked a b))
    [1; 3; 5; 7; 9; 13; 14; 15; 16; 17; 18; 19; 20; 22; 23])

let comparison (name:string) (tag:decl_kind) (a b:expr) : expr =
  app bool_sort name tag [a; b]

let bound_pair (variant:nat) : expr & expr =
  let x, y = atom A.int_s "x", atom A.int_s "y" in
  let r, t = atom A.real_s "r", atom A.real_s "t" in
  let zero, minus_one = num A.int_s 0, num A.int_s (-1) in
  let square = mul A.int_s [x; x] in
  let sum = add A.int_s [square; mul A.int_s [y; y]] in
  let negative = mul A.int_s [num A.int_s (-1); sum] in
  let ge = comparison ">=" op_arith_ge in
  let gt = comparison ">" op_arith_gt in
  let lt = comparison "<" op_arith_lt in
  let le = comparison "<=" op_arith_le in
  let malformed name tag parameters =
    App { decl_name = name; domain = [A.int_s; A.int_s]; range = A.int_s;
         interp = tag; int_params = parameters } [x; x] in
  match variant with
  | 0 -> ge square zero, R.true_expr
  | 1 -> ge square zero, R.false_expr
  | 2 -> ge (mul A.int_s [x; x; y; y]) zero, R.true_expr
  | 3 -> ge (mul A.int_s [x; x; x]) zero, R.true_expr
  | 4 -> lt sum minus_one, R.false_expr
  | 5 -> lt sum minus_one, R.true_expr
  | 6 -> ge sum minus_one, R.true_expr
  | 7 -> gt (add A.real_s [mul A.real_s [r; r]; mul A.real_s [t; t]])
            (num A.real_s (-1)), R.true_expr
  | 8 -> lt (add A.real_s [mul A.real_s [r; r]; mul A.real_s [t; t]])
            (num A.real_s 0), R.true_expr
  | 9 -> gt square zero, R.true_expr
  | 10 -> le negative zero, R.true_expr
  | 11 -> gt negative zero, R.true_expr
  | 12 -> ge (mul A.int_s [zero; x]) zero, R.true_expr
  | 13 -> ge (malformed "*" (Some op_arith_mul) [1]) zero, R.true_expr
  | 14 -> ge (malformed "*" None []) zero, R.true_expr
  | 15 -> ge (malformed "opaque" (Some op_arith_mul) []) zero, R.true_expr
  | 16 -> R.mk_eq_expr sum minus_one, R.false_expr
  | _ -> R.mk_eq_expr sum minus_one, R.true_expr

let lemma_bound_cases () : Lemma True =
  assert_norm (let a, b = bound_pair 0 in checked a b);
  assert_norm (let a, b = bound_pair 2 in checked a b);
  assert_norm (let a, b = bound_pair 4 in checked a b);
  assert_norm (let a, b = bound_pair 6 in checked a b);
  assert_norm (let a, b = bound_pair 7 in checked a b);
  assert_norm (let a, b = bound_pair 10 in checked a b);
  assert_norm (let a, b = bound_pair 12 in checked a b);
  assert_norm (let a, b = bound_pair 16 in checked a b);
  assert_norm (L.for_all (fun index ->
    let a, b = bound_pair index in not (checked a b)) [1; 3; 5; 8; 9; 11; 13; 14; 15; 17])

let floor_predicate_pair (variant:nat) : expr & expr =
  let r = atom A.real_s "r" in
  let floor = App RL.to_int_decl [r] in
  let two = num A.int_s 2 in
  let real_two, real_three = num A.real_s 2, num A.real_s 3 in
  let ge = comparison ">=" op_arith_ge in
  let gt = comparison ">" op_arith_gt in
  let lt = comparison "<" op_arith_lt in
  let le = comparison "<=" op_arith_le in
  let interval lower upper = app bool_sort "and" op_and [lower; upper] in
  match variant with
  | 0 -> le floor two, lt r real_three
  | 1 -> le floor two, le r real_three
  | 2 -> ge floor two, ge r real_two
  | 3 -> lt floor two, lt r real_two
  | 4 -> gt floor two, ge r real_three
  | 5 -> R.mk_eq_expr floor two, interval (ge r real_two) (lt r real_three)
  | 6 -> R.mk_eq_expr floor two, interval (gt r real_two) (lt r real_three)
  | 7 -> le floor (num A.int_s (-2)), lt r (num A.real_s (-1))
  | 8 -> le (App { RL.to_int_decl with interp = None } [r]) two, lt r real_three
  | 9 -> le (App { RL.to_int_decl with int_params = [1] } [r]) two, lt r real_three
  | 10 -> le (App { RL.to_int_decl with decl_name = "opaque" } [r]) two, lt r real_three
  | 11 -> le floor two, lt r real_two
  | _ -> R.mk_eq_expr floor two, interval (ge r real_two) (le r real_three)

let lemma_floor_predicate_cases () : Lemma True =
  assert_norm (L.for_all (fun index ->
    let a, b = floor_predicate_pair index in checked a b) [0; 2; 3; 4; 5; 7]);
  assert_norm (L.for_all (fun index ->
    let a, b = floor_predicate_pair index in not (checked a b)) [1; 6; 8; 9; 10; 11; 12])

let zero_pair (variant:nat) : expr & expr =
  let x, y, z = atom A.int_s "x", atom A.int_s "y", atom A.int_s "z" in
  let r, t = atom A.real_s "r", atom A.real_s "t" in
  let zero e = R.mk_eq_expr e (num (get_sort e) 0) in
  let and_zero a b = app bool_sort "and" op_and [zero a; zero b] in
  let or_zero a b = app bool_sort "or" op_or [zero a; zero b] in
  let sum = add A.int_s [mul A.int_s [x; x]; mul A.int_s [y; y]] in
  let real_sum = add A.real_s [mul A.real_s [r; r]; mul A.real_s [t; t]] in
  let malformed parameters tag =
    App { decl_name = "*"; domain = [A.int_s; A.int_s]; range = A.int_s;
          interp = tag; int_params = parameters } [x; y] in
  match variant with
  | 0 -> comparison "<=" op_arith_le sum (num A.int_s 0), and_zero x y
  | 1 -> zero sum, and_zero x y
  | 2 -> zero real_sum, and_zero r t
  | 3 -> zero (mul A.int_s [x; y]), or_zero x y
  | 4 -> zero (mul A.real_s [t; r]), or_zero r t
  | 5 -> zero (add A.int_s [mul A.int_s [x; y]; mul A.int_s [x; z]]),
         or_zero x (add A.int_s [y; z])
  | 6 -> zero sum, or_zero x y
  | 7 -> zero (mul A.int_s [x; y]), and_zero x y
  | 8 -> comparison "<" op_arith_lt sum (num A.int_s 0), and_zero x y
  | 9 -> R.mk_eq_expr sum (num A.int_s (-1)), and_zero x y
  | 10 -> zero (mul A.int_s [x; x]), or_zero x y
  | 11 -> zero (malformed [] None), or_zero x y
  | _ -> zero (malformed [1] (Some op_arith_mul)), or_zero x y

let consecutive_pair (variant:nat) : expr & expr =
  let x, y = atom A.int_s "x", atom A.int_s "y" in
  let r = atom A.real_s "r" in
  let shifted a n = add (get_sort a) [a; num (get_sort a) n] in
  let ge a b = comparison ">=" op_arith_ge a b in
  let product a b = mul (get_sort a) [a; b] in
  let bound a b = ge (product a b) (num (get_sort a) 0) in
  match variant with
  | 0 -> bound x (shifted x 1), R.true_expr
  | 1 -> bound (shifted x 1) x, R.true_expr
  | 2 -> bound x (shifted x (-1)), R.true_expr
  | 3 -> bound (shifted x (-1)) x, R.true_expr
  | 4 -> bound x (shifted x 1), R.false_expr
  | 5 -> bound x (shifted x 2), R.true_expr
  | 6 -> bound x (shifted x (-2)), R.true_expr
  | 7 -> comparison ">" op_arith_gt (product x (shifted x 1)) (num A.int_s 0), R.true_expr
  | 8 -> bound x (shifted y 1), R.true_expr
  | 9 -> bound r (shifted r 1), R.true_expr
  | 10 -> bound r (shifted r (-1)), R.true_expr
  | _ ->
    let bad = App { decl_name = "+"; domain = [A.int_s; A.int_s]; range = A.int_s;
                    interp = Some op_arith_add; int_params = [1] } [x; num A.int_s 1] in
    bound x bad, R.true_expr

let lemma_zero_and_consecutive_cases () : Lemma True =
  assert_norm (L.for_all (fun index -> let a, b = zero_pair index in checked a b) [0; 1; 2; 3; 4; 5]);
  assert_norm (L.for_all (fun index -> let a, b = zero_pair index in not (checked a b))
    [6; 7; 8; 9; 10; 11; 12]);
  assert_norm (L.for_all (fun index -> let a, b = consecutive_pair index in checked a b) [0; 1; 2; 3]);
  assert_norm (L.for_all (fun index -> let a, b = consecutive_pair index in not (checked a b))
    [4; 5; 6; 7; 8; 9; 10; 11])

let product_sign_pair (variant:nat) : expr & expr =
  let s = if variant = 3 || variant = 4 then A.real_s else A.int_s in
  let x, y, z = atom s "x", atom s "y", atom s "z" in
  let c = num s 0 in
  let ge a = comparison ">=" op_arith_ge a c in
  let zero a = R.mk_eq_expr a c in
  let disjoin a b = app bool_sort "or" op_or [a; b] in
  let factors = variant = 2 || variant = 4 in
  let second = if factors then add s [z; y] else y in
  let signs = R.mk_eq_expr (ge x) (ge second) in
  let different = R.mk_not_expr signs in
  let zeros = disjoin (zero x) (zero second) in
  let target = disjoin different zeros in
  let product = mul s [x; second] in
  let source = if factors then add s [mul s [x; y]; mul s [x; z]]
               else if variant = 1 then mul s [y; x] else product in
  let bound = comparison "<=" op_arith_le source c in
  match variant with
  | 0 | 1 | 2 | 3 | 4 -> bound, target
  | 5 -> comparison "<" op_arith_lt source c, target
  | 6 -> comparison "<=" op_arith_le source (num s (-1)), target
  | 7 -> bound, disjoin signs zeros
  | 8 -> bound, different
  | 9 -> comparison "<=" op_arith_le (mul s [x; x]) c, target
  | 10 ->
    let bad = App { R.not_decl with int_params = [1] } [signs] in
    bound, disjoin bad zeros
  | 11 ->
    let bad = App { decl_name = ">="; domain = [s; s]; range = bool_sort;
                    interp = Some op_arith_ge; int_params = [1] } [x; c] in
    bound, disjoin (R.mk_not_expr (R.mk_eq_expr bad (ge y))) zeros
  | _ -> bound, disjoin different (app bool_sort "and" op_and [zero x; zero y])

let lemma_product_sign_cases () : Lemma True =
  assert_norm (L.for_all (fun index -> let a, b = product_sign_pair index in checked a b)
    [0; 1; 2; 3; 4]);
  assert_norm (L.for_all (fun index -> let a, b = product_sign_pair index in not (checked a b))
    [5; 6; 7; 8; 9; 10; 11; 12])

let cast_comparison_pair (variant:nat) : expr & expr =
  let x, y = atom A.int_s "x", atom A.int_s "y" in
  let x = if variant = 5 then add A.int_s [x; y] else x in
  let real a = App RL.to_real_decl [a] in
  let floor a = App RL.to_int_decl [real a] in
  let difference a b = add A.int_s [floor a; mul A.int_s [num A.int_s (-1); floor b]] in
  let name, tag = match variant with
    | 1 -> "<", op_arith_lt | 2 -> ">=", op_arith_ge | 3 -> ">", op_arith_gt
    | _ -> "<=", op_arith_le in
  let compare a b = if variant = 4 then R.mk_eq_expr a b else comparison name tag a b in
  let source = compare (real x) (real y) in
  let target = compare (difference x y) (num A.int_s 0) in
  match variant with
  | 0 | 1 | 2 | 3 | 4 | 5 -> source, target
  | 6 -> source, comparison "<" op_arith_lt (difference x y) (num A.int_s 0)
  | 7 -> source, comparison "<=" op_arith_le (difference x y) (num A.int_s (-1))
  | 8 -> source, comparison "<=" op_arith_le (difference y x) (num A.int_s 0)
  | 9 ->
    let bad = App { RL.to_real_decl with interp = None } [x] in
    comparison "<=" op_arith_le bad (real y), target
  | 10 ->
    let bad = App { RL.to_int_decl with int_params = [1] } [real x] in
    source, comparison "<=" op_arith_le
      (add A.int_s [bad; mul A.int_s [num A.int_s (-1); floor y]]) (num A.int_s 0)
  | _ -> source, comparison "<=" op_arith_le (add A.int_s [floor x; floor y]) (num A.int_s 0)

let lemma_cast_comparison_cases () : Lemma True =
  assert_norm (L.for_all (fun index -> let a, b = cast_comparison_pair index in checked a b)
    [0; 1; 2; 3; 4; 5]);
  assert_norm (L.for_all (fun index -> let a, b = cast_comparison_pair index in not (checked a b))
    [6; 7; 8; 9; 10; 11])

let guarded_division_pair (variant:nat) : expr & expr =
  let x, y = atom A.int_s "x", atom A.int_s "y" in
  let x = if variant = 3 || variant = 4 then add A.int_s [x; y] else x in
  let d = if variant = 5 then add A.int_s [y; num A.int_s (-1)] else y in
  let literal n = App { decl_name = "Int"; domain = []; range = A.int_s;
                        interp = Some op_num_rational; int_params = [n; 1] } [] in
  let zero, one = literal 0, literal 1 in
  let quot = variant = 0 || variant = 3 || variant = 6 || variant = 9 || variant = 10 in
  let f = if quot then ID.quotient_decl else ID.remainder_decl in
  let apply a b = App f [a; b] in
  let nested = variant = 2 || variant = 5 || variant = 8 || variant = 11 in
  let source = if nested then apply (apply x d) d else apply x x in
  let guard = R.mk_eq_expr (if nested then d else x) zero in
  let yes = if nested then apply (apply x zero) zero else apply zero zero in
  let no = if nested then apply x d else if quot then one else zero in
  let choose a b = app A.int_s "if" op_ite [guard; a; b] in
  match variant with
  | 0 | 1 | 2 | 3 | 4 | 5 -> source, choose yes no
  | 6 | 7 -> source, choose zero no
  | 8 -> source, choose (apply x zero) no
  | 9 -> source, choose yes zero
  | 10 -> App { f with interp = None } [x; x], choose yes no
  | _ -> source, no

let lemma_guarded_division_cases () : Lemma True =
  assert_norm (L.for_all (fun index -> let a, b = guarded_division_pair index in checked a b)
    [0; 1; 2; 3; 4; 5]);
  assert_norm (L.for_all (fun index -> let a, b = guarded_division_pair index in not (checked a b))
    [6; 7; 8; 9; 10; 11])

let signed_remainder_pair (variant:nat) : expr & expr =
  let n = num A.int_s in
  let x, y = atom A.int_s "x", atom A.int_s "y" in
  let modulo a k = App ID.remainder_decl [a; n k] in
  let rem a k = App ID.signed_remainder_decl [a; n k] in
  let negative a = mul A.int_s [n (-1); a] in
  match variant with
  | 0 -> rem (n 7) 3, n 1
  | 1 -> rem (n (-7)) 3, n 2
  | 2 -> rem (n 7) (-3), n (-1)
  | 3 -> rem (n (-7)) (-3), n (-2)
  | 4 -> rem x 1, n 0
  | 5 -> rem x (-1), n 0
  | 6 -> rem x 3, modulo x 3
  | 7 -> rem x (-3), negative (modulo x (-3))
  | 8 -> let sum = add A.int_s [x; y] in rem sum 3, modulo sum 3
  | 9 -> App { ID.signed_remainder_decl with interp = None } [x; n 3], modulo x 3
  | 10 -> App { ID.signed_remainder_decl with int_params = [1] } [x; n 3], modulo x 3
  | 11 -> App { ID.signed_remainder_decl with interp = Some op_mod } [x; n 3], modulo x 3
  | 12 -> App { ID.signed_remainder_decl with decl_name = "mod" } [x; n 3], modulo x 3
  | 13 -> rem (n (-7)) (-3), n 2
  | 14 -> rem x (-3), modulo x (-3)
  | 15 -> rem x 3, negative (modulo x 3)
  | 16 -> rem x 0, n 0
  | 17 -> rem x 0, modulo x 0
  | 18 -> rem x 3, App { ID.remainder_decl with interp = None } [x; n 3]
  | 19 -> rem x 3, App { ID.remainder_decl with int_params = [1] } [x; n 3]
  | 20 -> rem x 3, modulo x 4
  | _ -> rem x 3, modulo y 3

let lemma_signed_remainder_cases () : Lemma True =
  assert_norm (L.for_all (fun index -> let a, b = signed_remainder_pair index in checked a b)
    [0; 1; 2; 3; 4; 5; 6; 7; 8; 17]);
  assert_norm (L.for_all (fun index -> let a, b = signed_remainder_pair index in not (checked a b))
    [9; 10; 11; 12; 13; 14; 15; 16; 18; 19; 20; 21])

let remainder_lowering_pair (variant:nat) : expr & expr =
  let n = num A.int_s in
  let x, y = atom A.int_s "x", atom A.int_s "y" in
  let d = if variant = 3 then n 0 else if variant = 4 then n (-3) else y in
  let d = if variant = 0 || variant = 9 || variant = 10 then n (-3) else d in
  let modulo = App ID.remainder_decl [x; d] in
  let source = App ID.signed_remainder_decl [x; d] in
  let minus = {
    decl_name = "-"; domain = [A.int_s]; range = A.int_s;
    interp = (if variant = 9 then None else Some op_arith_sub);
    int_params = (if variant = 10 then [1] else []);
  } in
  let negative = App minus [modulo] in
  let guard = app bool_sort ">=" op_arith_ge [d; n (if variant = 7 then 1 else 0)] in
  let guard = if variant = 5 then app bool_sort ">=" op_arith_ge [x; n 0] else guard in
  let guard = if variant = 12 then
    app bool_sort ">=" op_arith_gt [d; n 0] else guard in
  let yes = if variant = 6 then negative else modulo in
  let no =
    if variant = 6 then modulo
    else if variant = 2 then mul A.int_s [n (-1); modulo]
    else if variant = 8 then App minus [App ID.remainder_decl [y; d]]
    else negative in
  match variant with
  | 0 | 9 | 10 -> source, negative
  | 13 -> source, app A.int_s "if" op_ite
      [guard; App { ID.remainder_decl with interp = None } [x; d]; negative]
  | 14 -> App ID.signed_remainder_decl [x; n 0], n 0
  | 15 -> App ID.signed_remainder_decl [x; n 0], App ID.remainder_decl [y; n 0]
  | 16 -> source, modulo
  | 17 -> source, app A.int_s "if" op_ite [guard; modulo; mul A.int_s [n (-2); modulo]]
  | _ -> source, app A.int_s "if" (if variant = 11 then op_arith_add else op_ite) [guard; yes; no]

let lemma_remainder_lowering_cases () : Lemma True =
  assert_norm (L.for_all (fun index -> let a, b = remainder_lowering_pair index in checked a b)
    [0; 1; 2; 3; 4]);
  assert_norm (L.for_all (fun index -> let a, b = remainder_lowering_pair index in not (checked a b))
    [5; 6; 7; 8; 9; 10; 11; 12; 13; 14; 15; 16; 17])

let divisibility_pair (variant:nat) : expr & expr =
  let n = num A.int_s in
  let x, y = atom A.int_s "x", atom A.int_s "y" in
  let k = if variant = 1 then 1 else if variant = 2 then 4294967295 else 3 in
  let x = if variant = 3 then add A.int_s [x; y] else if variant = 4 then n (-7) else x in
  let f = Z3.Arith.Integer.Semantics.divisible_decl k in
  let f =
    match variant with
    | 5 -> { f with int_params = [0] }
    | 6 -> { f with int_params = [-3] }
    | 7 -> { f with int_params = [] }
    | 8 -> { f with int_params = [3; 3] }
    | 9 -> { f with interp = None }
    | 10 -> { f with interp = Some op_rem }
    | 11 -> { f with decl_name = "divides" }
    | 12 -> { f with domain = [A.real_s] }
    | 13 -> { f with domain = [BaseSort "Int"] }
    | 23 -> { f with int_params = [4294967296] }
    | _ -> f in
  let source_x = if variant = 12 then atom A.real_s "x"
                 else if variant = 13 then atom (BaseSort "Int") "x" else x in
  let modulo =
    if variant = 17 then { ID.remainder_decl with interp = None }
    else if variant = 18 then { ID.remainder_decl with int_params = [1] }
    else if variant = 21 then { ID.remainder_decl with interp = Some op_idiv }
    else ID.remainder_decl in
  let g = R.eq_decl A.int_s in
  let g = if variant = 19 then { g with interp = None }
          else if variant = 20 then { g with int_params = [1] } else g in
  let divisor = if variant = 5 then 0 else if variant = 14 then 4
                else if variant = 22 then -3 else k in
  App f [source_x], App g [
    App modulo [if variant = 15 then y else x; n divisor];
    n (if variant = 16 then 1 else 0)]

let lemma_divisibility_cases () : Lemma True =
  assert_norm (L.for_all (fun index -> let a, b = divisibility_pair index in checked a b)
    [0; 1; 2; 3; 4]);
  assert_norm (L.for_all (fun index -> let a, b = divisibility_pair index in not (checked a b))
    [5; 6; 7; 8; 9; 10; 11; 12; 13; 14; 15; 16; 17; 18; 19; 20; 21; 22; 23])

let native_identity_pair (variant:nat) : expr & expr =
  let family, mutation = variant % 4, variant / 4 in
  let s = if family = 0 || family = 3 then A.int_s else A.real_s in
  let x, y = atom s "x", atom s "y" in
  let name, tag =
    if family = 0 then "div", op_idiv
    else if family = 1 then "/", op_arith_div
    else if family = 2 then "to_real", op_to_real
    else "to_int", op_to_int in
  let f = { decl_name = name; domain = [s]; range = s;
            interp = Some tag; int_params = [] } in
  let f =
    if mutation = 3 then { f with interp = None }
    else if mutation = 4 then { f with int_params = [1] }
    else if mutation = 5 then { f with interp = Some op_mod }
    else if mutation = 6 then { f with decl_name = "identity" }
    else f in
  if mutation = 1 then x, App f [x]
  else if mutation = 2 then
    mul s [App f [add s [x; y]]; y],
    add s [mul s [x; y]; mul s [y; y]]
  else if mutation = 8 then App { f with domain = [] } [], x
  else if mutation = 9 then App { f with domain = [s; s] } [x; y], x
  else App f [x], (if mutation = 7 then y else x)

let lemma_native_identity_cases () : Lemma True =
  assert_norm (L.for_all (fun index -> let a, b = native_identity_pair index in P.check a b)
    [0; 1; 2; 3]);
  assert_norm (L.for_all (fun index -> let a, b = native_identity_pair index in P.check a b)
    [4; 5; 6; 7]);
  assert_norm (L.for_all (fun index -> let a, b = native_identity_pair index in P.check a b)
    [8; 9; 10; 11]);
  assert_norm (L.for_all (fun index -> let a, b = native_identity_pair index in not (P.check a b))
    [12; 13; 14; 15; 16; 17; 18; 19; 20; 21; 22; 23; 24; 25;
     26; 27; 28; 29; 30; 31; 32; 33; 34; 35; 36; 37; 38; 39])

let absolute_pair (variant:nat) : expr & expr =
  let s = A.int_s in
  let n = num s in
  let x, y = atom s "x", atom s "y" in
  let minus (e:expr) = app s "-" op_arith_sub [e] in
  let operand =
    if variant = 3 then n 7
    else if variant = 4 || variant = 11 || variant = 29 || variant = 30 then n (-7)
    else if variant = 5 then n 0
    else if variant = 6 then minus (n (-7))
    else if variant = 7 then add s [x; minus x]
    else if variant = 9 then minus (n 7)
    else if variant = 10 then add s [x; y]
    else if variant = 16 then atom A.real_s "x"
    else if variant = 17 then atom (BaseSort "Int") "x"
    else x in
  let f =
    match variant with
    | 12 -> { A.int_abs_decl with interp = None }
    | 13 -> { A.int_abs_decl with int_params = [0] }
    | 14 -> { A.int_abs_decl with interp = Some op_idiv }
    | 15 -> { A.int_abs_decl with decl_name = "absolute" }
    | 16 | 17 -> { A.int_abs_decl with domain = [get_sort operand] }
    | 18 -> { A.int_abs_decl with range = A.real_s }
    | 19 -> { A.int_abs_decl with domain = [] }
    | 20 -> { A.int_abs_decl with domain = [s; s] }
    | _ -> A.int_abs_decl in
  let source = App f (if variant = 19 then [] else if variant = 20 then [x; y] else [operand]) in
  let guard = app bool_sort (if variant = 25 then "<" else ">=")
    (if variant = 25 then op_arith_lt else op_arith_ge)
    [if variant = 23 then y else operand; n (if variant = 24 then 1 else 0)] in
  let guard = if variant = 26 then
    (match guard with App g args -> App { g with interp = None } args | _ -> guard) else guard in
  let no =
    if variant = 2 then mul s [n (-1); operand]
    else if variant = 22 then minus y
    else if variant = 28 then App {
      decl_name = "-"; domain = [s]; range = s; interp = None; int_params = [];
    } [operand]
    else minus operand in
  let target =
    if (variant >= 3 && variant <= 7) || variant = 9 || variant = 11 || variant = 29 || variant = 30 then
      n (if variant = 5 || variant = 7 then 0 else if variant = 29 then 8 else if variant = 30 then -7 else 7)
    else app s "if" (if variant = 27 then op_arith_add else op_ite)
      [guard; if variant = 21 then y else operand; no] in
  if variant = 1 || variant = 11 then target, source
  else if variant = 8 then add s [source; n 1], add s [target; n 1]
  else if variant = 31 then App A.int_abs_decl [y], target
  else source, target

let lemma_absolute_cases () : Lemma True =
  assert_norm (L.for_all (fun index -> let a, b = absolute_pair index in
    Z3.Arith.RewriteDispatch.check 8 a b) [0; 1; 2; 3; 4; 5; 6; 7; 8; 9; 10; 11]);
  assert_norm (L.for_all (fun index -> let a, b = absolute_pair index in
    not (Z3.Arith.RewriteDispatch.check 8 a b))
    [12; 13; 14; 15; 16; 17; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27; 28; 29; 30; 31])

let modular_inverse_pair (variant:nat) : expr & expr =
  let s = A.int_s in
  let n = num s in
  let x, y = atom s "x", atom s "y" in
  let plus a b = add s [a; b] in
  let times a b = mul s [a; b] in
  let k =
    if variant = 1 then -5 else if variant = 6 then 7
    else if variant = 7 then 1 else if variant = 8 || variant = 12 then 6
    else if variant = 17 then 0 else 5 in
  let u =
    if variant = 2 then -2 else if variant = 5 then -3
    else if variant = 6 || variant = 8 then 5
    else if variant = 7 || variant = 12 then 2
    else if variant = 15 then 4 else 3 in
  let operand = if variant = 2 then plus x y else x in
  let source = times (n u) operand in
  let source =
    if variant = 4 then plus source (plus (times (n 5) y) (n 10))
    else if variant = 10 then plus source (n 3)
    else if variant = 11 then plus (times (n 3) x) (plus (times (n 8) y) (n 5))
    else if variant = 28 then times (n u) (atom A.real_s "x")
    else if variant = 31 then plus source y
    else source in
  let target =
    if variant = 10 then plus x (n 1)
    else if variant = 11 then plus x y
    else if variant = 14 then y else operand in
  let c =
    if variant = 5 || variant = 8 then 4
    else if variant = 7 || variant = 9 then 0
    else if variant = 12 then 2 else if variant = 18 then 5
    else if variant = 20 then -1 else 1 in
  let t =
    if variant = 6 || variant = 13 then 3
    else if variant = 7 || variant = 9 then 0
    else if variant = 12 then 1 else if variant = 19 then 7
    else if variant = 21 then -3 else 2 in
  let modulo =
    if variant = 22 then { ID.remainder_decl with interp = None }
    else if variant = 23 then { ID.remainder_decl with int_params = [1] }
    else if variant = 24 then { ID.remainder_decl with decl_name = "rem" }
    else ID.remainder_decl in
  let eq = R.eq_decl s in
  let eq =
    if variant = 25 then { eq with interp = None }
    else if variant = 26 then { eq with int_params = [1] }
    else if variant = 27 then { eq with decl_name = "iff" }
    else eq in
  let left = App modulo (if variant = 29 then [source] else [source; n k]) in
  let a = App eq (if variant = 30 then [left; n c; n c] else [left; n c]) in
  let b = App (R.eq_decl s)
    [App ID.remainder_decl [target; n (if variant = 16 then 7 else k)]; n t] in
  if variant = 3 then b, a else a, b

let lemma_modular_inverse_cases () : Lemma True =
  assert_norm (L.for_all (fun index -> let a, b = modular_inverse_pair index in
    Z3.Arith.Integer.RewriteModular.check a b) [0; 1; 2; 3; 4; 5]);
  assert_norm (L.for_all (fun index -> let a, b = modular_inverse_pair index in
    Z3.Arith.Integer.RewriteModular.check a b) [6; 7; 8; 9; 10; 11]);
  assert_norm (L.for_all (fun index -> let a, b = modular_inverse_pair index in
    not (Z3.Arith.Integer.RewriteModular.check a b))
    [12; 13; 14; 15; 16; 17; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27; 28; 29; 30; 31])

let rec nested_sequence (depth:nat) (x:expr) : Tot expr (decreases depth) =
  if depth = 0 then x
  else App { decl_name = "sequence-f"; domain = [get_sort x]; range = get_sort x;
             interp = None; int_params = [] } [nested_sequence (depth - 1) x]

let length_pair (variant:nat) : expr & expr =
  let element =
    if variant = 8 || variant = 26 then A.int_s
    else if variant = 9 then ArraySort [A.int_s] A.int_s
    else if variant = 10 then bool_sort else SortApp CharSymbol [] in
  let seq_sort = SortApp SeqSymbol [element] in
  let x = atom (if variant = 21 then A.int_s else seq_sort) "text" in
  let x = if variant = 31 then nested_sequence 260 x else x in
  let canonical = Z3.Ast.Operators.length_decl element in
  let f =
    match variant with
    | 17 -> { canonical with interp = None }
    | 18 -> { canonical with interp = Some 413 }
    | 19 -> { canonical with decl_name = "length" }
    | 20 -> { canonical with int_params = [0] }
    | 21 -> { canonical with domain = [A.int_s] }
    | 22 -> { canonical with range = A.real_s }
    | 23 -> { canonical with range = BaseSort "Int" }
    | 24 -> { canonical with domain = [] }
    | 25 -> { canonical with decl_name = "seq.len" }
    | 26 -> { canonical with decl_name = "str.len" }
    | _ -> canonical in
  let length = App f (if variant = 24 then [] else [x]) in
  let rel, bound, reverse, false_result =
    match variant with
    | 2 | 16 -> A.Lt, 0, false, (variant <> 16)
    | 3 -> A.Gt, 0, true, true
    | 4 -> A.Ge, 0, false, false
    | 5 -> A.Le, 0, true, false
    | 6 | 11 -> A.Gt, (if variant = 11 then -123 else -1), false, false
    | 7 -> A.Lt, -1, true, false
    | 9 -> A.Ge, 0, false, false
    | 12 -> A.Le, 0, false, true
    | 13 -> A.Ge, 1, false, false
    | 14 -> A.Gt, 0, false, false
    | 15 -> A.Lt, 1, false, true
    | _ -> A.Le, -1, false, true in
  let value = num f.range bound in
  let value = if variant = 29 then
    (match value with App g args -> App { g with int_params = [-1; 2] } args | _ -> value)
    else value in
  let name, tag =
    match rel with
    | A.Le -> "<=", op_arith_le | A.Lt -> "<", op_arith_lt
    | A.Ge -> ">=", op_arith_ge | A.Gt -> ">", op_arith_gt | A.Eq -> "=", op_eq in
  let comparison = app bool_sort name tag
    (if reverse then [value; length] else [length; value]) in
  let comparison =
    match comparison with
    | App g args ->
      App (if variant = 27 then { g with int_params = [0] }
           else if variant = 28 then { g with interp = None }
           else if variant = 30 then { g with interp = Some op_arith_ge } else g) args
    | _ -> comparison in
  let target = if false_result then R.false_expr else R.true_expr in
  if variant = 1 then target, comparison else comparison, target

let lemma_length_cases () : Lemma True =
  assert_norm (L.for_all (fun index -> let a, b = length_pair index in
    Z3.Arith.RewriteDispatch.leaf a b) [0; 1; 2; 3; 4; 5]);
  assert_norm (L.for_all (fun index -> let a, b = length_pair index in
    Z3.Arith.RewriteDispatch.leaf a b) [6; 7; 8; 9; 10; 11]);
  assert_norm (L.for_all (fun index -> let a, b = length_pair index in
    not (Z3.Arith.RewriteDispatch.leaf a b)) [12; 13; 14; 15; 16; 17; 18; 19; 20; 21]);
  assert_norm (L.for_all (fun index -> let a, b = length_pair index in
    not (Z3.Arith.RewriteDispatch.leaf a b)) [22; 23; 24; 25; 26; 27; 28; 29; 30; 31])

let rec power_operand (depth:nat) (x:expr) : Tot expr (decreases depth) =
  if depth = 0 then x
  else App { decl_name = "f"; domain = [A.int_s]; range = A.int_s;
             interp = None; int_params = [] } [power_operand (depth - 1) x]

[@@"opaque_to_smt"]
let power_pair (variant:nat) : expr & expr =
  let n = num A.int_s in
  let x, y = atom A.int_s "x", atom A.int_s "y" in
  let f = Z3.Ast.Operators.int_power_decl in
  let pow a b = App f [a; b] in
  if variant = 0 then pow (n 1) y, n 1
  else if variant = 1 then n 1, pow x (n 0)
  else if variant = 2 then pow x (n 1), x
  else if variant = 3 then pow (n 2) (n 5), n 32
  else if variant = 4 then pow (n 2) (n 64), n 18446744073709551616
  else if variant = 5 then pow (n 2) (n (-3)), n 0
  else if variant = 6 then pow (n (-1)) (n (-3)), n (-1)
  else if variant = 7 then pow (n 0) (n 0), n 1
  else if variant = 8 then pow (n (-1)) (n (-4)), n 1
  else if variant = 9 then pow (n 0) (n (-1)), n 0
  else if variant = 10 then pow (n 2) (n 5), n 31
  else if variant = 11 then pow x (n 1), y
  else if variant = 12 then pow x (n (-1)), n 0
  else if variant = 13 then
    app A.real_s "^" op_power [num A.real_s 1; atom A.real_s "r"], num A.real_s 1
  else if variant = 14 then App { f with interp = None } [n 1; y], n 1
  else if variant = 15 then App { f with decl_name = "power" } [n 1; y], n 1
  else if variant = 16 then App { f with int_params = [0] } [n 1; y], n 1
  else if variant = 17 then App { f with interp = Some op_mul } [n 1; y], n 1
  else if variant = 18 then App { f with domain = [A.int_s] } [n 1], n 1
  else if variant = 19 then pow (n 2) (n 65), n 36893488147419103232
  else if variant = 20 then pow (power_operand 260 x) (n 0), n 1
  else
    let s = BaseSort "Int" in
    let fake = { f with domain = [s; s]; range = s } in
    App fake [num s 1; atom s "e"], num s 1

let lemma_power_cases () : Lemma True =
  assert_norm (let a, b = power_pair 0 in Z3.Arith.RewriteDispatch.leaf a b);
  assert_norm (let a, b = power_pair 1 in Z3.Arith.RewriteDispatch.leaf a b);
  assert_norm (let a, b = power_pair 2 in Z3.Arith.RewriteDispatch.leaf a b);
  assert_norm (let a, b = power_pair 3 in Z3.Arith.RewriteDispatch.leaf a b);
  assert_norm (let a, b = power_pair 4 in Z3.Arith.RewriteDispatch.leaf a b);
  assert_norm (let a, b = power_pair 5 in Z3.Arith.RewriteDispatch.leaf a b);
  assert_norm (let a, b = power_pair 6 in Z3.Arith.RewriteDispatch.leaf a b);
  assert_norm (let a, b = power_pair 7 in Z3.Arith.RewriteDispatch.leaf a b);
  assert_norm (let a, b = power_pair 8 in Z3.Arith.RewriteDispatch.leaf a b);
  assert_norm (let a, b = power_pair 9 in Z3.Arith.RewriteDispatch.leaf a b);
  assert_norm (let a, b = power_pair 10 in not (Z3.Arith.RewriteDispatch.leaf a b));
  assert_norm (let a, b = power_pair 11 in not (Z3.Arith.RewriteDispatch.leaf a b));
  assert_norm (let a, b = power_pair 12 in not (Z3.Arith.RewriteDispatch.leaf a b));
  assert_norm (let a, b = power_pair 13 in not (Z3.Arith.RewriteDispatch.leaf a b));
  assert_norm (let a, b = power_pair 14 in not (Z3.Arith.RewriteDispatch.leaf a b));
  assert_norm (let a, b = power_pair 15 in not (Z3.Arith.RewriteDispatch.leaf a b));
  assert_norm (let a, b = power_pair 16 in not (Z3.Arith.RewriteDispatch.leaf a b));
  assert_norm (let a, b = power_pair 17 in not (Z3.Arith.RewriteDispatch.leaf a b));
  assert_norm (let a, b = power_pair 18 in not (Z3.Arith.RewriteDispatch.leaf a b));
  assert_norm (let a, b = power_pair 19 in not (Z3.Arith.RewriteDispatch.leaf a b));
  assert_norm (let a, b = power_pair 20 in not (Z3.Arith.RewriteDispatch.leaf a b));
  assert_norm (let a, b = power_pair 21 in not (Z3.Arith.RewriteDispatch.leaf a b))

[@@"opaque_to_smt"]
let power_choice_pair (variant:nat) : expr & expr =
  let n = num A.int_s in
  let x, y = atom A.int_s "x", atom A.int_s "y" in
  let f = Z3.Ast.Operators.int_power_decl in
  let pow a b = App f [a; b] in
  let eq a b = App (R.eq_decl A.int_s) [a; b] in
  let ite guard yes no = App (T.ite_decl A.int_s) [guard; yes; no] in
  let neg base yes unit rest =
    ite (eq base (n 1)) yes (ite (eq base (n (-1))) unit rest) in
  let negative base exponent =
    neg base (n 1) (n (if exponent % 2 = 0 then 1 else -1)) (n 0) in
  let zero exponent = ite (eq exponent (n 0)) (n 1) (n 0) in
  let parity_with g exponent divisor =
    ite (eq (App g [exponent; n divisor]) (n 0)) (n 1) (n (-1)) in
  let parity exponent = parity_with ID.remainder_decl exponent 2 in
  if variant = 0 then pow x (n (-3)), negative x (-3)
  else if variant = 1 then pow x (n (-4)), negative x (-4)
  else if variant = 2 then negative x (-3), pow x (n (-3))
  else if variant = 3 then pow (n 0) y, zero y
  else if variant = 4 then zero y, pow (n 0) y
  else if variant = 5 then pow (n (-1)) y, parity y
  else if variant = 6 then parity y, pow (n (-1)) y
  else if variant = 7 then
    let base = add A.int_s [x; y] in pow base (n (-1)), negative base (-1)
  else if variant = 8 then
    let exponent = add A.int_s [x; y] in pow (n 0) exponent, zero exponent
  else if variant = 9 then pow (n 1) (n (-3)), negative (n 1) (-3)
  else if variant = 10 then pow (n 0) (n (-1)), negative (n 0) (-1)
  else if variant = 11 then pow (n (-1)) (n (-3)), parity (n (-3))
  else if variant = 12 then pow x (n (-3)), negative x (-4)
  else if variant = 13 then pow x (n (-4)), negative x (-3)
  else if variant = 14 then pow x (n (-3)), neg x (n 0) (n (-1)) (n 0)
  else if variant = 15 then pow x (n (-3)), neg x (n 1) (n (-1)) (n 1)
  else if variant = 16 then pow x (n (-3)), negative y (-3)
  else if variant = 17 then
    pow x (n (-3)), ite (eq x (n 1)) (n 1) (ite (eq y (n (-1))) (n (-1)) (n 0))
  else if variant = 18 then pow x (n 3), negative x (-3)
  else if variant = 19 then pow x y, negative x (-3)
  else if variant = 20 then
    app A.real_s "^" op_power [num A.real_s 0; atom A.real_s "r"],
    App (T.ite_decl A.real_s)
      [App (R.eq_decl A.real_s) [atom A.real_s "r"; num A.real_s 0];
       num A.real_s 1; num A.real_s 0]
  else if variant = 21 then App { f with interp = None } [x; n (-3)], negative x (-3)
  else if variant = 22 then App { f with decl_name = "power" } [x; n (-3)], negative x (-3)
  else if variant = 23 then App { f with int_params = [0] } [x; n (-3)], negative x (-3)
  else if variant = 24 then App { f with interp = Some op_mul } [x; n (-3)], negative x (-3)
  else if variant = 25 then
    App { f with domain = [A.int_s] } [x], negative x (-3)
  else if variant = 26 then
    let s = BaseSort "Int" in
    App { f with domain = [s; s]; range = s } [num s 0; atom s "e"], num s 0
  else if variant = 27 then
    pow (n 0) y, App { (T.ite_decl A.int_s) with decl_name = "ite" } [eq y (n 0); n 1; n 0]
  else if variant = 28 then
    pow (n 0) y, App { (T.ite_decl A.int_s) with interp = None } [eq y (n 0); n 1; n 0]
  else if variant = 29 then
    pow (n 0) y,
    ite (App { (R.eq_decl A.int_s) with interp = None } [y; n 0]) (n 1) (n 0)
  else if variant = 30 then pow (n (-1)) y, parity_with ID.remainder_decl y 3
  else if variant = 31 then pow (n (-1)) y, parity_with ID.quotient_decl y 2
  else if variant = 32 then
    pow (n (-1)) y, parity_with { ID.remainder_decl with interp = None } y 2
  else if variant = 33 then pow (n (-1)) y, parity x
  else if variant = 34 then
    pow (n (-1)) y, ite (eq (App ID.remainder_decl [y; n 2]) (n 0)) (n 1) (n 0)
  else if variant = 35 then pow (n 0) y, ite (eq y (n 1)) (n 1) (n 0)
  else if variant = 36 then pow (n 0) y, ite (eq y (n 0)) (n 0) (n 1)
  else if variant = 37 then
    let base = power_operand 260 x in pow base (n (-3)), negative base (-3)
  else if variant = 38 then
    pow (n (-1)) y, parity_with { ID.remainder_decl with int_params = [2] } y 2
  else pow (n 0) y, zero x

let lemma_power_choice_cases () : Lemma True =
  assert_norm (let a, b = power_choice_pair 0 in PW.check a b);
  assert_norm (let a, b = power_choice_pair 1 in PW.check a b);
  assert_norm (let a, b = power_choice_pair 2 in PW.check a b);
  assert_norm (let a, b = power_choice_pair 3 in PW.check a b);
  assert_norm (let a, b = power_choice_pair 4 in PW.check a b);
  assert_norm (let a, b = power_choice_pair 5 in PW.check a b);
  assert_norm (let a, b = power_choice_pair 6 in PW.check a b);
  assert_norm (let a, b = power_choice_pair 7 in PW.check a b);
  assert_norm (let a, b = power_choice_pair 8 in PW.check a b);
  assert_norm (let a, b = power_choice_pair 9 in PW.check a b);
  assert_norm (let a, b = power_choice_pair 10 in PW.check a b);
  assert_norm (let a, b = power_choice_pair 11 in PW.check a b);
  assert_norm (let a, b = power_choice_pair 12 in not (PW.check a b));
  assert_norm (let a, b = power_choice_pair 13 in not (PW.check a b));
  assert_norm (let a, b = power_choice_pair 14 in not (PW.check a b));
  assert_norm (let a, b = power_choice_pair 15 in not (PW.check a b));
  assert_norm (let a, b = power_choice_pair 16 in not (PW.check a b));
  assert_norm (let a, b = power_choice_pair 17 in not (PW.check a b));
  assert_norm (let a, b = power_choice_pair 18 in not (PW.check a b));
  assert_norm (let a, b = power_choice_pair 19 in not (PW.check a b));
  assert_norm (let a, b = power_choice_pair 20 in not (PW.check a b));
  assert_norm (let a, b = power_choice_pair 21 in not (PW.check a b));
  assert_norm (let a, b = power_choice_pair 22 in not (PW.check a b));
  assert_norm (let a, b = power_choice_pair 23 in not (PW.check a b));
  assert_norm (let a, b = power_choice_pair 24 in not (PW.check a b));
  assert_norm (let a, b = power_choice_pair 25 in not (PW.check a b));
  assert_norm (let a, b = power_choice_pair 26 in not (PW.check a b));
  assert_norm (let a, b = power_choice_pair 27 in not (PW.check a b));
  assert_norm (let a, b = power_choice_pair 28 in not (PW.check a b));
  assert_norm (let a, b = power_choice_pair 29 in not (PW.check a b));
  assert_norm (let a, b = power_choice_pair 30 in not (PW.check a b));
  assert_norm (let a, b = power_choice_pair 31 in not (PW.check a b));
  assert_norm (let a, b = power_choice_pair 32 in not (PW.check a b));
  assert_norm (let a, b = power_choice_pair 33 in not (PW.check a b));
  assert_norm (let a, b = power_choice_pair 34 in not (PW.check a b));
  assert_norm (let a, b = power_choice_pair 35 in not (PW.check a b));
  assert_norm (let a, b = power_choice_pair 36 in not (PW.check a b));
  assert_norm (let a, b = power_choice_pair 37 in not (PW.check a b));
  assert_norm (let a, b = power_choice_pair 38 in not (PW.check a b));
  assert_norm (let a, b = power_choice_pair 39 in not (PW.check a b))

let modulo_range_pair (variant:nat) : expr & expr =
  let n = num A.int_s in
  let x = atom A.int_s "x" in
  let d = if variant = 1 || variant = 6 then -5 else if variant = 4 then 0 else 5 in
  let bound = if variant = 2 then 6 else if variant = 5 then 4 else if variant = 6 then -5 else 5 in
  let f =
    if variant = 7 then { ID.remainder_decl with interp = None }
    else if variant = 8 then { ID.remainder_decl with int_params = [1] }
    else if variant = 9 then { ID.remainder_decl with decl_name = "rem" }
    else ID.remainder_decl in
  let x = if variant = 3 then App ID.remainder_decl [x; n 7] else x in
  let comparison = {
    decl_name = "<"; domain = [A.int_s; A.int_s]; range = bool_sort;
    interp = (if variant = 11 then None else Some op_arith_lt); int_params = [];
  } in
  App comparison [App f [x; n d]; n bound], (if variant = 10 then R.false_expr else R.true_expr)

let lemma_modulo_range_cases () : Lemma True =
  assert_norm (L.for_all (fun index -> let a, b = modulo_range_pair index in checked a b) [0; 1; 2; 3]);
  assert_norm (L.for_all (fun index -> let a, b = modulo_range_pair index in not (checked a b))
    [4; 5; 6; 7; 8; 9; 10; 11])

let modular_normalization_pair (variant:nat) : expr & expr =
  let x, y = atom A.int_s "x", atom A.int_s "y" in
  let n = num A.int_s in
  let plus a b = add A.int_s [a; b] in
  let times a b = mul A.int_s [a; b] in
  let modulo a d = App ID.remainder_decl [a; d] in
  let term = if variant = 4 then times x y else x in
  let source = plus (times (n 7) term) (n 8) in
  let reduced = plus (times (n 2) term) (n 3) in
  let d = n (if variant = 1 then -5 else 5) in
  match variant with
  | 0 | 1 | 4 -> modulo source d, modulo reduced d
  | 2 -> modulo (plus x (times (n 4) y)) y, modulo x y
  | 3 -> modulo x (times (n (-1)) y), modulo x y
  | 5 -> modulo (plus x (times (n 0) y)) (n 0), modulo x (n 0)
  | 6 -> modulo source d, modulo (plus (times (n 3) x) (n 3)) d
  | 7 -> modulo source d, modulo (plus (times (n 2) x) (n 2)) d
  | 8 -> modulo source d, modulo reduced (n 3)
  | 9 -> modulo (plus x (times (n 4) y)) y, modulo (plus x (n 1)) y
  | 10 -> modulo x (times (n (-2)) y), modulo x y
  | 11 -> modulo (plus x (n 1)) (n 0), modulo x (n 0)
  | 12 -> App { ID.remainder_decl with interp = None } [source; d], modulo reduced d
  | _ -> App { ID.remainder_decl with int_params = [1] } [source; d], modulo reduced d

let lemma_modular_normalization_cases () : Lemma True =
  assert_norm (L.for_all (fun index -> let a, b = modular_normalization_pair index in checked a b)
    [0; 1; 2; 3; 4; 5]);
  assert_norm (L.for_all (fun index -> let a, b = modular_normalization_pair index in not (checked a b))
    [6; 7; 8; 9; 10; 11; 12; 13])

let modular_congruence_pair (variant:nat) : expr & expr =
  let x, y = atom A.int_s "x", atom A.int_s "y" in
  let c = atom bool_sort "c" in
  let n = num A.int_s in
  let plus a b = add A.int_s [a; b] in
  let times a b = mul A.int_s [a; b] in
  let modulo a d = App ID.remainder_decl [a; d] in
  let choose guard yes no = app A.int_s "if" op_ite [guard; yes; no] in
  let d = n (if variant = 1 then -5 else 5) in
  let source = modulo (plus (modulo x d) y) d in
  let reduced = modulo (plus x y) d in
  match variant with
  | 0 | 1 -> source, reduced
  | 2 -> modulo (times (modulo x d) y) d, modulo (times x y) d
  | 3 -> modulo (plus y (modulo x d)) d, modulo (plus y x) d
  | 4 -> modulo (times (n 2) x) (n 6), times (n 2) (modulo x (n 3))
  | 5 -> modulo (times (n 2) x) (n (-6)), times (n 2) (modulo x (n (-3)))
  | 6 | 7 ->
    let a, b = if variant = 6 then n 3, n 5 else n 0, n (-3) in
    modulo x (choose c a b), choose c (modulo x a) (modulo x b)
  | 8 -> modulo (plus (modulo x (n 3)) y) d, reduced
  | 9 -> modulo (plus (modulo x (n 0)) y) (n 0), modulo (plus x y) (n 0)
  | 10 -> modulo (times (n 2) x) (n 6), times (n 2) (modulo x (n 2))
  | 11 -> modulo (times (n 2) x) (n 6), times (n 3) (modulo x (n 3))
  | 12 -> modulo (times (n 0) x) (n 0), times (n 0) (modulo x (n 0))
  | 13 -> modulo x (choose c (n 3) (n 5)), choose c (modulo x (n 5)) (modulo x (n 3))
  | 14 -> modulo x (choose c (n 3) (n 5)),
         choose (atom bool_sort "other") (modulo x (n 3)) (modulo x (n 5))
  | 16 -> modulo (times y (modulo x d)) d, modulo (times y x) d
  | _ ->
    let bad = { decl_name = "+"; domain = [A.int_s; A.int_s]; range = A.int_s;
                interp = Some op_plus; int_params = [1] } in
    modulo (App bad [modulo x d; y]) d, reduced

let lemma_modular_congruence_cases () : Lemma True =
  assert_norm (L.for_all (fun index -> let a, b = modular_congruence_pair index in checked a b)
    [0; 1; 2; 3; 4; 5; 6; 7; 16]);
  assert_norm (L.for_all (fun index -> let a, b = modular_congruence_pair index in not (checked a b))
    [8; 9; 10; 11; 12; 13; 14; 15])
