module ArenaBvDivisionTests

open Z3.Ast.Syntax
module B = Z3.Bv.Syntax
module D = Z3.Bv.Division
module L = Z3.Bv.Linear
module O = Z3.Bv.Overflow
module P = Z3.Bv.Distribution
module R = Z3.Proof.Clause

let variable (w:pos) (name:string) : expr =
  App { decl_name = name; domain = []; range = B.bv_sort w;
        interp = None; int_params = [] } []

let operation (n:nat) : decl_kind =
  if n = 0 then B.op_udiv_i else if n = 1 then B.op_urem_i
  else if n = 2 then B.op_sdiv_i else if n = 3 then B.op_srem_i else B.op_smod_i

let positive_pair (n:nat) : expr & expr =
  let w = if n < 16 then 1 else if n < 32 then 8 else if n < 48 then 65 else 256 in
  let x = variable w "x" in
  let y = variable w "y" in
  let z = variable w "z" in
  let t = variable w "t" in
  if n < 64 then
    let k = n % 16 in
    if k < 5 then
      let op = operation k in
      D.application w (D.regular op) x y, D.application w op x y
    else if k = 5 then
      D.application w B.op_udiv_i (B.literal w 1) (B.literal w 0), B.literal w (pow2 w - 1)
    else if k = 6 then
      D.application w B.op_sdiv_i (B.literal w (pow2 w - 1)) (B.literal w 0), B.literal w 1
    else if k = 7 then
      D.application w B.op_urem_i (B.literal w 1) (B.literal w 0), B.literal w 1
    else if k < 12 then
      let op = if k = 8 then B.op_udiv_i else if k = 9 then B.op_sdiv_i
               else if k = 10 then B.op_urem_i else B.op_srem_i in
      let signed = k = 9 || k = 11 in
      let extend e = if signed then O.extension true w e else B.concat w w (B.literal w 0) e in
      B.order_slice (w + w) (w - 1) 0 (D.application (w + w) op (extend x) (extend y)),
      D.application w op x y
    else if k = 12 then
      let first = B.literal w (if w = 1 then 1 else 12) in
      let last = B.literal w (if w = 1 then 1 else 3) in
      D.application w B.op_srem (D.application w B.op_srem_i x first) last,
      D.application w B.op_srem_i x last
    else if k = 13 then
      P.term w L.Mul [P.term w L.Add [x; y]; P.term w L.Add [z; t]],
      P.term w L.Add [P.term w L.Mul [x; z]; P.term w L.Mul [y; z];
                     P.term w L.Mul [x; t]; P.term w L.Mul [y; t]]
    else if k = 14 then
      P.term w L.Mul [P.term w L.Add [x; y]; z],
      P.term w L.Add [P.term w L.Mul [x; z]; P.term w L.Mul [y; z]]
    else
      P.term w L.Add [P.term w L.Mul [x; y]; P.term w L.Mul [x; z]],
      P.term w L.Add [P.term w L.Mul [x; P.term w L.Add [y; z]]; B.literal w 0]
  else if n < 79 then
    let w = if n < 69 then 8 else if n < 74 then 65 else 256 in
    let k = (n - 64) % 5 in
    let op = operation k in
    let negative = k >= 2 in
    let answer = if k = 0 then 6 else if k = 1 then 1
                 else if k = 2 then pow2 w - 6 else if k = 3 then pow2 w - 1 else 2 in
    D.application w op (B.literal w (if negative then pow2 w - 19 else 19)) (B.literal w 3),
    B.literal w answer
  else if n < 85 then
    let w = if n < 81 then 8 else if n < 83 then 65 else 256 in
    let x = variable w "x" in
    if n % 2 = 1 then
      R.mk_eq_expr (D.application w B.op_urem_i x (B.literal w 5)) (B.literal w 5), R.false_expr
    else
      R.mk_eq_expr (B.literal w 1) (D.application w B.op_urem_i x (B.literal w (pow2 w - 1))),
      R.mk_eq_expr x (B.literal w 1)
  else if n = 85 then
    D.application 8 B.op_sdiv_i (B.literal 8 128) (B.literal 8 255), B.literal 8 128
  else if n = 86 then
    D.application 8 B.op_srem_i (B.literal 8 128) (B.literal 8 255), B.literal 8 0
  else
    let first = B.literal 8 (if n = 87 then 12 else 244) in
    let last = B.literal 8 (if n = 88 then 3 else 253) in
    let x = variable 8 "x" in
    D.application 8 B.op_srem (D.application 8 B.op_srem_i x first) last,
    D.application 8 B.op_srem_i x last

let negative_pair (n:nat) : expr & expr =
  let x = variable 8 "x" in
  let y = variable 8 "y" in
  let z = variable 8 "z" in
  let source = D.application 8 B.op_udiv_i x y in
  let narrow op signed operand =
    B.order_slice 16 7 0
      (D.application 16 op (O.extension signed 8 x) (O.extension signed 8 operand)) in
  match n with
  | 0 -> source, D.application 8 B.op_urem x y
  | 1 -> source, D.application 16 B.op_udiv_i (variable 16 "x") (variable 16 "y")
  | 2 -> source, D.application 8 B.op_udiv_i x z
  | 3 -> D.application 8 B.op_udiv_i (B.literal 8 19) (B.literal 8 0), B.literal 8 0
  | 4 -> D.application 8 B.op_udiv_i (B.literal 8 19) (B.literal 8 3), B.literal 8 7
  | 5 -> D.application 8 B.op_srem_i (B.literal 8 19) (B.literal 8 0), B.literal 8 0
  | 6 -> narrow B.op_sdiv_i false y, D.application 8 B.op_sdiv_i x y
  | 7 -> B.order_slice 16 8 1 (D.application 16 B.op_udiv_i
           (O.extension false 8 x) (O.extension false 8 y)), source
  | 8 -> narrow B.op_udiv_i false z, source
  | 9 -> narrow B.op_smod_i true y, D.application 8 B.op_smod_i x y
  | 10 -> R.mk_eq_expr (D.application 8 B.op_urem_i x (B.literal 8 0)) (B.literal 8 5), R.false_expr
  | 11 -> R.mk_eq_expr (D.application 8 B.op_urem_i x (B.literal 8 5)) (B.literal 8 1),
          R.mk_eq_expr x (B.literal 8 1)
  | 12 -> R.mk_eq_expr (D.application 8 B.op_urem_i x (B.literal 8 128)) (B.literal 8 1),
          R.mk_eq_expr x (B.literal 8 1)
  | 13 -> D.application 8 B.op_srem (D.application 8 B.op_srem_i x (B.literal 8 13)) (B.literal 8 3),
          D.application 8 B.op_srem_i x (B.literal 8 3)
  | 14 -> D.application 8 B.op_srem (D.application 8 B.op_srem_i x (B.literal 8 12)) (B.literal 8 0),
          D.application 8 B.op_srem_i x (B.literal 8 0)
  | 15 -> D.application 8 B.op_srem (D.application 8 B.op_srem_i x (B.literal 8 12)) (B.literal 8 3),
          D.application 8 B.op_srem_i y (B.literal 8 3)
  | 16 -> P.term 8 L.Mul [x; P.term 8 L.Add [y; z]], P.term 8 L.Mul [x; y]
  | 17 -> P.term 8 L.Mul [P.term 8 L.Add [x; y]; z],
          P.term 8 L.Add [P.term 8 L.Mul [x; z]; P.term 8 L.Mul [y; y]]
  | 18 -> D.application 8 B.op_sdiv_i (B.literal 8 128) (B.literal 8 255), B.literal 8 127
  | 19 -> D.application 4097 B.op_udiv_i (variable 4097 "x") (variable 4097 "y"),
          D.application 4097 B.op_udiv (variable 4097 "x") (variable 4097 "y")
  | _ -> (match source with
    | App f args ->
      let bad = if n = 20 then { f with interp = None }
                else if n = 21 then { f with domain = [B.bv_sort 8] }
                else if n = 22 then { f with int_params = [8; 8] } else f in
      (if n = 23 then D.application 8 B.op_udiv_i (Var 0 (B.bv_sort 8)) y else App bad args),
      D.application 8 B.op_udiv x y
    | _ -> source, R.false_expr)

let checked (a b:expr) : bool = D.check a b || P.check a b

let rec positive_cases (n:nat) : Tot bool (decreases n) =
  if n = 0 then true else
  let a, b = positive_pair (n - 1) in checked a b && checked b a && positive_cases (n - 1)

let rec negative_cases (n:nat) : Tot bool (decreases n) =
  if n = 0 then true else
  let a, b = negative_pair (n - 1) in not (checked a b) && not (checked b a) && negative_cases (n - 1)

let lemma_examples () : Lemma True =
  assert_norm (positive_cases 90);
  assert_norm (negative_cases 24)
