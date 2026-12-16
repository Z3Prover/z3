module Z3.Bv.PriorityTests

open Z3.Ast.Syntax
module B = Z3.Bv.Syntax
module C = Z3.Bv.RewriteDispatch
module L = FStar.List.Tot
module Linear = Z3.Bv.Linear
module R = Z3.Proof.Clause
module Slice = Z3.Bv.Slice

let variable (w:pos) (name:string) : expr =
  App { decl_name = name; domain = []; range = B.bv_sort w;
        interp = None; int_params = [] } []

let term (w:pos) (op:decl_kind) (args:list expr) : expr =
  App { decl_name = "bv-priority"; domain = L.map (fun _ -> B.bv_sort w) args;
        range = B.bv_sort w; interp = Some op; int_params = [w] } args

let equality_cases (w:pos) : bool =
  let x = variable w "x" in let y = variable w "y" in
  let num n = B.literal w (n % pow2 w) in
  let add a b = term w B.op_add [a; b] in
  let twice = term w B.op_mul [num 2; x] in
  let product = term w B.op_mul [x; y] in
  Linear.check_equality (R.mk_eq_expr (add x (num 3)) (add y (num 1)))
          (R.mk_eq_expr x (add y (num (-2)))) &&
  Linear.check_equality (R.mk_eq_expr (add x y) (add y (num 3))) (R.mk_eq_expr x (num 3)) &&
  Linear.check_equality (R.mk_eq_expr (add twice y) y) (R.mk_eq_expr twice (num 0)) &&
  Linear.check_equality (R.mk_eq_expr (add product x) (add product y)) (R.mk_eq_expr x y) &&
  not (Linear.check_equality (R.mk_eq_expr (add x (num 3)) (add y (num 1)))
               (R.mk_eq_expr x (add y (num (-1)))))

let even_coefficient_control () : bool =
  let x = variable 8 "x" in
  let twice = term 8 B.op_mul [B.literal 8 2; x] in
  not (Linear.check_equality (R.mk_eq_expr twice (B.literal 8 0))
               (R.mk_eq_expr x (B.literal 8 0)))

let lemma_equality_cases () : Lemma True =
  assert_norm (equality_cases 1);
  assert_norm (equality_cases 8);
  assert_norm (equality_cases 65);
  assert_norm (equality_cases 256);
  assert_norm (even_coefficient_control ())

let concat4 (w:pos) (a b c d:expr) : expr =
  B.concat w (3 * w) a (B.concat w (2 * w) b (B.concat w w c d))

let packing_pair (w:pos) (op:decl_kind) : expr & expr =
  let a = variable w "a" in let b = variable w "b" in
  let c = variable w "c" in let d = variable w "d" in
  let z = B.literal w 0 in
  term (4 * w) op [concat4 w a z z z; concat4 w z b z z;
                   concat4 w z z c z; concat4 w z z z d],
  concat4 w a b c d

let packing_cases (w:pos) : bool =
  let a, b = packing_pair w B.op_or in
  let x, y = packing_pair w B.op_xor in
  Slice.check a b && Slice.check x y &&
  not (Slice.check a (concat4 w (variable w "d") (variable w "b")
                            (variable w "c") (variable w "a")))

let packing_controls () : bool =
  let x = variable 8 "x" in let y = variable 8 "y" in
  let z = B.literal 8 0 in
  let overlapping = term 16 B.op_or [B.concat 8 8 x z; B.concat 8 8 y z] in
  let source, target = packing_pair 8 B.op_or in
  not (Slice.check overlapping (B.concat 8 8 x y)) &&
  (match source with
   | App f args ->
     not (Slice.check (App { f with int_params = [32; 0] } args) target) &&
     not (Slice.check (App { f with interp = None } args) target) &&
     not (Slice.check (App { f with range = B.bv_sort 31 } args) target)
   | _ -> false)

let lemma_packing_cases () : Lemma True =
  assert_norm (packing_cases 1);
  assert_norm (packing_cases 8);
  assert_norm (packing_cases 16);
  assert_norm (packing_controls ())

let public_dispatch_cases () : bool =
  let x = variable 2 "x" in let y = variable 2 "y" in
  let add a b = term 2 B.op_add [a; b] in
  let source = R.mk_eq_expr (add x y) (add y (B.literal 2 3)) in
  let even = R.mk_eq_expr (term 2 B.op_mul [B.literal 2 2; x]) (B.literal 2 0) in
  let packed, target = packing_pair 1 B.op_or in
  C.check source (R.mk_eq_expr x (B.literal 2 3)) &&
  not (C.check source (R.mk_eq_expr x (B.literal 2 2))) &&
  not (C.check even (R.mk_eq_expr x (B.literal 2 0))) &&
  C.check packed target

let lemma_public_dispatch_cases () : Lemma True =
  assert_norm (public_dispatch_cases ())
