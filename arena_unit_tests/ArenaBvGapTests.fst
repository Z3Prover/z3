module ArenaBvGapTests

open Z3.Ast.Syntax
module A = Z3.Arith.Linear.Syntax
module B = Z3.Bv.Syntax
module C = Z3.Bv.Conversion
module Conv = ArenaBvConversionTests
module D = ArenaBvDivisionTests
module G = Z3.Bv.Division
module L = Z3.Bv.Linear
module P = Z3.Bv.Distribution
module R = Z3.Proof.Clause
module RB = Z3.Bv.RemainderBound
module Rot = Z3.Bv.SymbolicRotate
module S = Z3.Bv.Signed
module Scoped = Z3.Bv.ScopedConcat
module Tags = Z3.Ast.Tags

let rotate (w:pos) (left:bool) (x n:expr) : expr =
  App { decl_name = if left then "ext_rotate_left" else "ext_rotate_right";
        domain = [B.bv_sort w; B.bv_sort w]; range = B.bv_sort w;
        interp = Some (if left then B.op_ext_rotate_left else B.op_ext_rotate_right);
        int_params = [w] } [x; n]

let conversion_pair (w:pos) (multiply:bool) (x y:expr) : expr & expr =
  let op = if multiply then L.Mul else L.Add in
  Conv.to_integer false w (P.term w op [x; y]),
  Conv.arithmetic (if multiply then Tags.op_mul else Tags.op_plus)
    (if multiply then "*" else "+")
    [Conv.to_integer false w x; Conv.to_integer false w y]

let remainder_pair (w:pos) (divisor cutoff threshold:int) : expr & expr =
  let x = D.variable w "x" in
  let rem = G.application w B.op_srem_i x (B.literal w divisor) in
  let product = P.term w L.Mul [B.literal w (pow2 w - 1); rem] in
  S.compare w B.op_sle (P.term w L.Add [x; product]) (B.literal w cutoff),
  S.compare w B.op_sle x (B.literal w threshold)

let combine_amounts (w:pos) (same:bool) (x y:expr) : expr =
  if same then P.term w L.Add [x; y]
  else App { decl_name = "bvsub"; domain = [B.bv_sort w; B.bv_sort w];
             range = B.bv_sort w; interp = Some B.op_sub; int_params = [w] } [x; y]

let positive_pair (n:nat) : expr & expr =
  if n < 12 then
    let k = n / 2 in
    let w = if k = 0 then 1 else if k = 1 then 8 else if k = 2 then 13
            else if k = 3 then 65 else if k = 4 then 256 else 4096 in
    let x = D.variable w "x" in
    let y = D.variable w "y" in
    let left = n % 2 = 0 in
    rotate w left (rotate w (not left) x y) y, x
  else if n < 28 then
    let k = (n - 12) / 4 in
    let w = if k = 0 then 1 else if k = 1 then 8 else if k = 2 then 16 else 256 in
    let j = (n - 12) % 4 in
    let left = j < 2 in
    let same = j % 2 = 0 in
    let x = D.variable w "x" in
    let y = D.variable w "y" in
    let z = D.variable w "z" in
    rotate w left (rotate w (if same then left else not left) x y) z,
    rotate w left x (combine_amounts w same z y)
  else if n < 36 then
    let k = (n - 28) / 2 in
    let m = if k = 0 then 1 else if k = 1 then 4 else if k = 2 then 32 else 128 in
    let x = B.concat m m (B.literal m 0) (D.variable m "x") in
    let y = B.concat m m (B.literal m 0) (D.variable m "y") in
    conversion_pair (m + m) (n % 2 = 1) x y
  else
    let w = if n = 36 then 2 else if n = 37 then 8 else if n = 38 then 65 else 256 in
    if w = 2 then remainder_pair w 1 1 1 else remainder_pair w 3 6 8

let negative_pair (n:nat) : expr & expr =
  if n < 8 then
    let w = if n < 4 then 13 else 65 in
    let x = D.variable w "x" in
    let y = D.variable w "y" in
    let z = D.variable w "z" in
    let same = n % 2 = 0 in
    let left = n % 4 < 2 in
    rotate w left (rotate w (if same then left else not left) x y) z,
    rotate w left x (combine_amounts w same z y)
  else if n < 16 then
    let k = (n - 8) / 2 in
    let w = if k = 0 then 2 else if k = 1 then 8 else if k = 2 then 65 else 256 in
    conversion_pair w (n % 2 = 1) (D.variable w "x") (D.variable w "y")
  else if n < 20 then
    let x = D.variable 8 "x" in
    let y = D.variable 8 "y" in
    let source = rotate 8 true (rotate 8 false x y) y in
    let broken = match source with
      | App f args ->
        if n = 16 then App { f with interp = None } args
        else if n = 17 then App { f with int_params = [8; 8] } args
        else if n = 18 then App { f with range = B.bv_sort 7 } args
        else App { f with domain = [B.bv_sort 7; B.bv_sort 8] } args
      | _ -> source in
    broken, x
  else if n = 20 then remainder_pair 8 0 6 5
  else if n = 21 then remainder_pair 8 3 5 7
  else if n = 22 then remainder_pair 8 3 6 9
  else remainder_pair 8 255 6 4

let checked (a b:expr) : bool = C.check a b || Rot.check a b || RB.check a b

let rec positive_cases (n:nat) : Tot bool (decreases n) =
  if n = 0 then true else
  let a, b = positive_pair (n - 1) in checked a b && checked b a && positive_cases (n - 1)

let rec negative_cases (n:nat) : Tot bool (decreases n) =
  if n = 0 then true else
  let a, b = negative_pair (n - 1) in
  not (checked a b) && not (checked b a) && negative_cases (n - 1)

let scoped_pair (index:nat) : expr & expr =
  let word = B.concat 4 4 (D.variable 4 "h") (D.variable 4 "l") in
  let v = Var index (B.bv_sort 8) in
  let source = R.mk_eq_expr word v in
  let c:B.concatenation = { B.left_width = 4; B.right_width = 4;
                           B.left = D.variable 4 "h"; B.right = D.variable 4 "l" } in
  let eqs = [R.mk_eq_expr c.left (Scoped.projection c v true);
             R.mk_eq_expr c.right (Scoped.projection c v false)] in
  source, App (R.and_decl eqs) eqs

let lemma_examples () : Lemma True =
  assert_norm (positive_cases 40);
  assert_norm (negative_cases 24);
  assert_norm (let a, b = scoped_pair 0 in Scoped.check [B.bv_sort 8] a b);
  assert_norm (let a, b = scoped_pair 1 in Scoped.check [B.bv_sort 4; B.bv_sort 8] a b);
  assert_norm (let a, b = scoped_pair 0 in not (Scoped.check [] a b));
  assert_norm (let a, b = scoped_pair 0 in not (Scoped.check [B.bv_sort 4] a b));
  assert_norm (let a, b = scoped_pair 1 in not (Scoped.check [B.bv_sort 8] a b))
