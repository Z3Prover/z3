module ArenaBvConversionTests

open Z3.Ast.Syntax
module A = Z3.Arith.Linear.Syntax
module B = Z3.Bv.Syntax
module C = Z3.Bv.Conversion
module L = FStar.List.Tot
module R = Z3.Proof.Clause
module T = Z3.Ast.Tags

let variable (s:sort) (name:string) : expr =
  App {decl_name = name; domain = []; range = s; interp = None; int_params = []} []

let integer (n:int) : expr =
  App {decl_name = "Int"; domain = []; range = A.int_s;
       interp = Some T.op_num_rational; int_params = [n; 1]} []

let cast (w:int) (x:expr) : expr =
  App {decl_name = "int_to_bv"; domain = [A.int_s]; range = B.bv_sort w;
       interp = Some B.op_int2bv; int_params = [w]} [x]

let to_integer (signed:bool) (w:int) (x:expr) : expr =
  App {decl_name = if signed then "sbv_to_int" else "ubv_to_int";
       domain = [B.bv_sort w]; range = A.int_s;
       interp = Some (if signed then B.op_sbv2int else B.op_ubv2int);
       int_params = [w]} [x]

let arithmetic (op:decl_kind) (name:string) (args:list expr) : expr =
  App {decl_name = name; domain = L.map (fun _ -> A.int_s) args; range = A.int_s;
       interp = Some op; int_params = []} args

let word_operation (w:int) (op:decl_kind) (name:string) (args:list expr) : expr =
  App {decl_name = name; domain = L.map (fun _ -> B.bv_sort w) args; range = B.bv_sort w;
       interp = Some op; int_params = [w]} args

let extend (signed:bool) (w extra:int) (x:expr) : expr =
  App {decl_name = if signed then "sign_extend" else "zero_extend";
       domain = [B.bv_sort w]; range = B.bv_sort (w + extra);
       interp = Some (if signed then B.op_sign_extend else B.op_zero_extend);
       int_params = [w; extra]} [x]

let signed_expansion (w:pos) (x:expr) : expr =
  let condition =
    App {decl_name = "bit2bool"; domain = [B.bv_sort w]; range = bool_sort;
         interp = Some B.op_bit2bool; int_params = [w; w - 1]} [x] in
  let u = to_integer false w x in
  App (B.term_ite_decl A.int_s)
    [condition; arithmetic T.op_plus "+" [u; integer (-pow2 w)]; u]

let positive_pair (n:nat) : expr & expr =
  let x = variable (B.bv_sort 8) "x" in
  let h = variable (B.bv_sort 4) "h" in
  let l = variable (B.bv_sort 4) "l" in
  let i = variable A.int_s "i" in
  let j = variable A.int_s "j" in
  match n with
  | 0 -> cast 8 (integer 258), B.literal 8 2
  | 1 -> cast 8 (to_integer false 8 x), x
  | 2 -> cast 4 (to_integer false 8 x), B.order_slice 8 3 0 x
  | 3 -> cast 12 (to_integer false 8 x), B.concat 4 8 (B.literal 4 0) x
  | 4 -> cast 4 (to_integer true 8 x), B.order_slice 8 3 0 x
  | 5 -> cast 12 (to_integer true 8 x), extend true 8 4 x
  | 6 ->
    cast 8 (arithmetic T.op_plus "+" [i; j]),
    word_operation 8 B.op_add "bvadd" [cast 8 i; cast 8 j]
  | 7 ->
    cast 8 (arithmetic T.op_arith_sub "-" [i; j]),
    word_operation 8 B.op_add "bvadd"
      [cast 8 i; word_operation 8 B.op_neg "bvneg" [cast 8 j]]
  | 8 -> to_integer true 8 x, signed_expansion 8 x
  | 9 -> to_integer false 8 (B.literal 8 255), integer 255
  | 10 -> to_integer true 8 (B.literal 8 255), integer (-1)
  | 11 ->
    to_integer false 8 (B.concat 4 4 h l),
    arithmetic T.op_plus "+"
      [arithmetic T.op_mul "*" [integer 16; to_integer false 4 h]; to_integer false 4 l]
  | 12 -> R.mk_eq_expr (to_integer false 8 x) (integer 42), R.mk_eq_expr x (B.literal 8 42)
  | 13 ->
    R.mk_eq_expr (to_integer false 8 x) (to_integer false 4 h),
    R.mk_eq_expr x (B.concat 4 4 (B.literal 4 0) h)
  | 14 -> cast 1 (integer (-1)), B.literal 1 1
  | 15 -> cast 66 (integer (pow2 80 + pow2 65)), B.literal 66 (pow2 65)
  | 16 ->
    let wide = variable (B.bv_sort 66) "wide" in
    cast 65 (to_integer true 66 wide), B.order_slice 66 64 0 wide
  | 17 ->
    let bit = variable (B.bv_sort 1) "bit" in
    cast 66 (to_integer true 1 bit), extend true 1 65 bit
  | 18 ->
    let bit = variable (B.bv_sort 1) "bit" in
    R.mk_eq_expr (to_integer false 1 bit) (integer 2), R.false_expr
  | 19 ->
    let wide = variable (B.bv_sort 66) "wide" in
    R.mk_eq_expr (integer (-1)) (to_integer false 66 wide), R.false_expr
  | 20 ->
    cast 8 (arithmetic T.op_arith_sub "-" [i]),
    word_operation 8 B.op_neg "bvneg" [cast 8 i]
  | 21 ->
    cast 8 (arithmetic T.op_mul "*" [integer 3; i]),
    word_operation 8 B.op_mul "bvmul" [B.literal 8 3; cast 8 i]
  | 22 ->
    cast 8 (arithmetic T.op_mul "*" [i; j]),
    word_operation 8 B.op_mul "bvmul" [cast 8 i; cast 8 j]
  | 23 ->
    let k = variable A.int_s "k" in
    cast 8 (arithmetic T.op_arith_mul "*" [i; j; k]),
    word_operation 8 B.op_mul "bvmul" [cast 8 i; cast 8 j; cast 8 k]
  | _ ->
    R.mk_eq_expr (to_integer false 8 x) (to_integer false 4 h),
    R.mk_eq_expr x (extend false 4 4 h)

let negative_pair (n:nat) : expr & expr =
  let x = variable (B.bv_sort 8) "x" in
  let i = variable A.int_s "i" in
  let a, b = positive_pair 0 in
  match n with
  | 0 -> (match a with App f args -> App {f with interp = None} args | _ -> a), b
  | 1 -> (match a with App f args -> App {f with int_params = [8; 8]} args | _ -> a), b
  | 2 -> (match a with App f args -> App {f with domain = [B.bv_sort 8]} args | _ -> a), b
  | 3 -> cast 0 (integer 1), B.literal 1 1
  | 4 -> cast 4097 (integer 1), B.literal 4097 1
  | 5 -> cast 12 (to_integer true 8 x), extend false 8 4 x
  | 6 -> cast 12 (to_integer false 8 x), extend true 8 4 x
  | 7 -> cast 4 (to_integer false 8 x), B.order_slice 8 4 1 x
  | 8 -> cast 8 (to_integer false 4 (cast 4 i)), cast 8 i
  | 9 ->
    R.mk_eq_expr (to_integer false 8 x) (integer (-1)), R.mk_eq_expr x (B.literal 8 255)
  | 10 -> to_integer true 8 x, to_integer false 8 x
  | 11 -> to_integer false 4 x, to_integer false 8 x
  | 12 ->
    let wrong = signed_expansion 8 x in
    let swapped = match wrong with App f [c; t; u] -> App f [c; u; t] | _ -> wrong in
    to_integer true 8 x, swapped
  | 13 ->
    let j = variable A.int_s "j" in
    cast 8 (arithmetic T.op_mul "*" [i; j]),
    word_operation 8 B.op_mul "bvmul" [cast 8 i; cast 8 i]
  | 14 ->
    let h = variable (B.bv_sort 4) "h" in
    R.mk_eq_expr (to_integer false 8 x) (to_integer false 4 h),
    R.mk_eq_expr x (extend true 4 4 h)
  | _ ->
    let h = variable (B.bv_sort 4) "h" in
    let wrong = match extend false 4 4 h with
      | App f args -> App {f with int_params = [4; 5]} args
      | e -> e in
    R.mk_eq_expr (to_integer false 8 x) (to_integer false 4 h),
    R.mk_eq_expr x wrong

let test_conversion_rules () : Lemma True =
  assert_norm (let a, b = positive_pair 0 in C.check a b);
  assert_norm (let a, b = positive_pair 1 in C.check a b);
  assert_norm (let a, b = positive_pair 2 in C.check a b);
  assert_norm (let a, b = positive_pair 3 in C.check a b);
  assert_norm (let a, b = positive_pair 4 in C.check a b);
  assert_norm (let a, b = positive_pair 5 in C.check a b);
  assert_norm (let a, b = positive_pair 6 in C.check a b);
  assert_norm (let a, b = positive_pair 7 in C.check a b);
  assert_norm (let a, b = positive_pair 8 in C.check a b);
  assert_norm (let a, b = positive_pair 9 in C.check a b);
  assert_norm (let a, b = positive_pair 10 in C.check a b);
  assert_norm (let a, b = positive_pair 11 in C.check a b);
  assert_norm (let a, b = positive_pair 12 in C.check a b);
  assert_norm (let a, b = positive_pair 13 in C.check a b);
  assert_norm (let a, b = positive_pair 14 in C.check a b);
  assert_norm (let a, b = positive_pair 15 in C.check a b);
  assert_norm (let a, b = positive_pair 16 in C.check a b);
  assert_norm (let a, b = positive_pair 17 in C.check a b);
  assert_norm (let a, b = positive_pair 18 in C.check a b);
  assert_norm (let a, b = positive_pair 19 in C.check a b);
  assert_norm (let a, b = positive_pair 20 in C.check a b);
  assert_norm (let a, b = positive_pair 21 in C.check a b);
  assert_norm (let a, b = positive_pair 22 in C.check a b);
  assert_norm (let a, b = positive_pair 23 in C.check a b);
  assert_norm (let a, b = positive_pair 24 in C.check a b)

let test_conversion_refusals () : Lemma True =
  assert_norm (let a, b = negative_pair 0 in not (C.check a b));
  assert_norm (let a, b = negative_pair 1 in not (C.check a b));
  assert_norm (let a, b = negative_pair 2 in not (C.check a b));
  assert_norm (let a, b = negative_pair 3 in not (C.check a b));
  assert_norm (let a, b = negative_pair 4 in not (C.check a b));
  assert_norm (let a, b = negative_pair 5 in not (C.check a b));
  assert_norm (let a, b = negative_pair 6 in not (C.check a b));
  assert_norm (let a, b = negative_pair 7 in not (C.check a b));
  assert_norm (let a, b = negative_pair 8 in not (C.check a b));
  assert_norm (let a, b = negative_pair 9 in not (C.check a b));
  assert_norm (let a, b = negative_pair 10 in not (C.check a b));
  assert_norm (let a, b = negative_pair 11 in not (C.check a b));
  assert_norm (let a, b = negative_pair 12 in not (C.check a b));
  assert_norm (let a, b = negative_pair 13 in not (C.check a b));
  assert_norm (let a, b = negative_pair 14 in not (C.check a b));
  assert_norm (let a, b = negative_pair 15 in not (C.check a b))
