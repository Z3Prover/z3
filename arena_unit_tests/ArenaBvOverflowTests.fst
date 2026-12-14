module ArenaBvOverflowTests

open Z3.Ast.Syntax
module B = Z3.Bv.Syntax
module O = Z3.Bv.Overflow
module R = Z3.Proof.Clause
module S = Z3.Bv.Signed

let variable (w:pos) (name:string) : expr =
  App { decl_name = name; domain = []; range = B.bv_sort w;
        interp = None; int_params = [] } []

let definition_operands (w:pos) (n:nat) (x y:expr) : expr & expr =
  let same = R.mk_eq_expr (O.sign w x) (O.sign w y) in
  let product (signed:bool) =
    O.arithmetic (w + w) B.op_mul (O.extension signed w x) (O.extension signed w y) in
  match n with
  | 0 -> O.application w B.op_nego [x], R.mk_eq_expr x (B.literal w (pow2 (w - 1)))
  | 1 -> O.application w B.op_sdivo [x; y],
      O.conjunction (R.mk_eq_expr x (B.literal w (pow2 (w - 1))))
                    (R.mk_eq_expr y (B.literal w (pow2 w - 1)))
  | 2 -> O.application w B.op_uaddo [x; y],
      B.unsigned w B.op_ult (O.arithmetic w B.op_add x y) x
  | 3 -> O.application w B.op_usubo [x; y], B.unsigned w B.op_ult x y
  | 4 -> O.application w B.op_saddo [x; y],
      O.conjunction same
        (R.mk_not_expr (R.mk_eq_expr (O.sign w x) (O.sign w (O.arithmetic w B.op_add x y))))
  | 5 -> O.application w B.op_ssubo [x; y],
      O.conjunction (R.mk_not_expr same)
        (R.mk_not_expr (R.mk_eq_expr (O.sign w x) (O.sign w (O.arithmetic w B.op_sub x y))))
  | 6 -> O.application w B.op_umulo [x; y],
      R.mk_not_expr (O.application w B.op_umul_noovfl [x; y])
  | 7 -> O.application w B.op_smulo [x; y],
      R.mk_not_expr (O.conjunction (O.application w B.op_smul_noovfl [x; y])
                                   (O.application w B.op_smul_noudfl [x; y]))
  | 8 -> O.application w B.op_umul_noovfl [x; y],
      R.mk_eq_expr (B.order_slice (w + w) (w + w - 1) w (product false)) (B.literal w 0)
  | 9 -> O.application w B.op_smul_noovfl [x; y],
      S.compare (w + w) B.op_sle (product true) (B.literal (w + w) (pow2 (w - 1) - 1))
  | _ -> O.application w B.op_smul_noudfl [x; y],
      S.compare (w + w) B.op_sle (B.literal (w + w) (pow2 (w + w) - pow2 (w - 1))) (product true)

let definition_pair (w:pos) (n:nat) : expr & expr =
  definition_operands w n (variable w "x") (variable w "y")

let positive_pair (n:nat) : expr & expr =
  if n < 44 then
    let w = if n < 11 then 1 else if n < 22 then 8 else if n < 33 then 65 else 256 in
    definition_pair w (n % 11)
  else if n < 60 then
    let x = variable 8 "x" in
    match n with
    | 44 -> O.application 8 B.op_umul_noovfl [x; B.literal 8 1], R.true_expr
    | 45 -> O.application 8 B.op_smul_noovfl [x; B.literal 8 0], R.true_expr
    | 46 -> O.application 8 B.op_smul_noudfl [x; B.literal 8 1], R.true_expr
    | 47 -> O.application 8 B.op_smul_noudfl [B.literal 8 128; B.literal 8 2], R.false_expr
    | 48 -> O.application 1 B.op_smul_noovfl [B.literal 1 1; B.literal 1 1], R.false_expr
    | 49 -> O.application 1 B.op_smul_noudfl [B.literal 1 1; B.literal 1 1], R.true_expr
    | 50 -> O.application 1 B.op_uaddo [B.literal 1 1; B.literal 1 1], R.true_expr
    | 51 -> O.application 1 B.op_saddo [B.literal 1 1; B.literal 1 1], R.true_expr
    | 52 -> O.application 1 B.op_ssubo [B.literal 1 0; B.literal 1 1], R.true_expr
    | 53 -> O.application 8 B.op_umul_noovfl [B.literal 8 255; B.literal 8 2], R.false_expr
    | 54 -> O.application 8 B.op_smul_noovfl [B.literal 8 255; B.literal 8 2], R.true_expr
    | 55 -> O.application 65 B.op_smul_noudfl
        [B.literal 65 (pow2 64); B.literal 65 2], R.false_expr
    | 56 -> definition_operands 8 8 x (B.literal 8 1)
    | 57 -> definition_operands 8 9 x (B.literal 8 0)
    | 58 -> definition_operands 8 10 (B.literal 8 128) (B.literal 8 2)
    | _ -> definition_operands 8 9 (B.literal 8 255) (B.literal 8 2)
  else
    let w = if n < 62 then 1 else if n < 64 then 8 else if n < 66 then 65 else 256 in
    let x = variable w "x" in
    let y = variable w "y" in
    let unsigned = n % 2 = 0 in
    let a, _ = definition_operands w (if unsigned then 6 else 7) x y in
    let _, upper = definition_operands w (if unsigned then 8 else 9) x y in
    let _, lower = definition_operands w 10 x y in
    a, R.mk_not_expr (if unsigned then upper else O.conjunction upper lower)

let negative_pair (n:nat) : expr & expr =
  let x = variable 8 "x" in
  let y = variable 8 "y" in
  let source, target = definition_pair 8 0 in
  match source with
  | App f args ->
    (match n with
     | 0 -> App { f with int_params = [] } args, target
     | 1 -> App { f with int_params = [8; 0] } args, target
     | 2 -> App { f with int_params = [7] } args, target
     | 3 -> App { f with range = B.bv_sort 1 } args, target
     | 4 -> App { f with domain = [B.bv_sort 7] } args, target
     | 5 -> App { f with interp = None } args, target
     | 6 -> App { f with interp = Some 999 } args, target
     | 7 -> O.application 8 B.op_nego [x; y], target
     | 8 -> O.application 8 B.op_uaddo [x], R.true_expr
     | 9 -> O.application 8 B.op_uaddo [x; y; x], R.true_expr
     | 10 -> O.application 8 B.op_nego [Var 0 (B.bv_sort 8)],
         R.mk_eq_expr (Var 0 (B.bv_sort 8)) (B.literal 8 128)
     | 11 ->
       let wide = variable 4097 "wide" in
       O.application 4097 B.op_nego [wide], R.mk_eq_expr wide (B.literal 4097 (pow2 4096))
     | 12 -> source, R.mk_not_expr target
     | 13 ->
       let a, _ = definition_pair 8 9 in
       a, S.compare 16 B.op_sle
         (O.arithmetic 16 B.op_mul (O.extension false 8 x) (O.extension false 8 y))
         (B.literal 16 127)
     | 14 ->
       let a, _ = definition_pair 8 10 in
       a, S.compare 16 B.op_sle (B.literal 16 65409)
         (O.arithmetic 16 B.op_mul (O.extension true 8 x) (O.extension true 8 y))
     | 15 ->
       let a, _ = definition_pair 8 4 in
       a, O.conjunction (R.mk_eq_expr (O.sign 8 x) (O.sign 8 y))
         (R.mk_eq_expr (O.sign 8 x) (O.sign 8 (O.arithmetic 8 B.op_add x y)))
     | 16 ->
       let bit = variable 1 "bit" in
       O.application 1 B.op_smul_noovfl [bit; B.literal 1 1], R.true_expr
     | 17 ->
       O.application 1 B.op_smul_noovfl [B.literal 1 1; B.literal 1 1], R.true_expr
     | 18 ->
       O.application 8 B.op_uaddo [x; y],
       B.unsigned 8 B.op_ule (O.arithmetic 8 B.op_add x y) x
     | 19 -> source, R.mk_eq_expr x (B.literal 8 129)
     | 20 ->
       O.application 8 B.op_sdivo [x; y],
       O.conjunction (R.mk_eq_expr x (B.literal 8 128)) (R.mk_eq_expr y (B.literal 8 0))
     | 21 ->
       let a, _ = definition_pair 8 7 in
       let upper = O.application 8 B.op_smul_noovfl [x; y] in
       let lower = O.application 8 B.op_smul_noudfl [x; y] in
       a, R.mk_not_expr (App (R.or_decl [upper; lower]) [upper; lower])
     | 22 ->
       let a, _ = definition_pair 8 5 in
       a, O.conjunction (R.mk_eq_expr (O.sign 8 x) (O.sign 8 y))
         (R.mk_not_expr (R.mk_eq_expr (O.sign 8 x) (O.sign 8 (O.arithmetic 8 B.op_sub x y))))
     | _ ->
       O.application 8 B.op_smul_noudfl [B.literal 8 128; B.literal 8 2], R.true_expr)
  | _ -> source, R.false_expr

let rec positive_cases (n:nat) : Tot bool (decreases n) =
  if n = 0 then true
  else let a, b = positive_pair (n - 1) in
    O.check a b && O.check b a && positive_cases (n - 1)

let rec negative_cases (n:nat) : Tot bool (decreases n) =
  if n = 0 then true
  else let a, b = negative_pair (n - 1) in
    not (O.check a b) && not (O.check b a) && negative_cases (n - 1)

let lemma_examples () : Lemma True =
  assert_norm (positive_cases 68);
  assert_norm (negative_cases 24)
