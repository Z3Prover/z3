module Z3.Bv.Division

#set-options "--fuel 2 --ifuel 0 --z3rlimit 10 --smtencoding.elim_box true --smtencoding.nl_arith_repr native"

open Z3.Ast.Syntax
open Z3.Bv.Equality
open Z3.Bv.Syntax
module B = Z3.Bv.Syntax
module BV = Z3.Bv.Soundness
module C = Z3.Bv.Conversion
module D = Z3.Ast.Scope
module E = Z3.Bv.Equality
module M = FStar.Math.Lemmas
module R = Z3.Proof.Clause
module S = Z3.Bv.Signed
module Slice = Z3.Bv.Slice
module U = FStar.UInt

#push-options "--fuel 4"
private let lemma_binary_shape (e:expr) (c:B.unsigned_comparison)
  : Lemma (requires D.scoped [] e /\ binary e == Some c)
          (ensures c.width <= 4096 /\ get_sort e == B.bv_sort c.width /\
            D.scoped [] c.lhs /\ D.scoped [] c.rhs /\
            get_sort c.lhs == B.bv_sort c.width /\ get_sort c.rhs == B.bv_sort c.width /\
            (match e with App _ args -> args == [c.lhs; c.rhs] | _ -> False) /\
            (internal c.relation \/ c.relation = B.op_udiv \/ c.relation = B.op_urem \/
             c.relation = B.op_sdiv \/ c.relation = B.op_srem \/ c.relation = B.op_smod) /\
            (if internal c.relation then True
             else if c.relation = B.op_udiv || c.relation = B.op_urem then
               (match e with App f args -> B.operation f args == Some (c.width, c.relation) | _ -> False)
             else S.binary e == Some c))
  =
  match e with
  | App f [x; y] ->
    (match f.int_params, f.interp with
     | [w], Some op ->
       assert (w > 0);
       assert (c == { B.width = w; B.relation = op; B.lhs = x; B.rhs = y });
       assert (f.domain == [B.bv_sort w; B.bv_sort w])
     | _, _ -> ())
  | _ -> ()
#pop-options

private let lemma_binary (number:expr -> GTot int) (truth:expr -> GTot bool)
                         (e:expr) (c:B.unsigned_comparison)
  : Lemma (requires context number truth /\ D.scoped [] e /\ binary e == Some c)
          (ensures c.width <= 4096 /\ get_sort e == B.bv_sort c.width /\
            D.scoped [] c.lhs /\ D.scoped [] c.rhs /\
            get_sort c.lhs == B.bv_sort c.width /\ get_sort c.rhs == B.bv_sort c.width /\
            0 <= number c.lhs /\ number c.lhs < pow2 c.width /\
            0 <= number c.rhs /\ number c.rhs < pow2 c.width /\
            number e == value c.width c.relation (number c.lhs) (number c.rhs))
  =
  lemma_binary_shape e c;
  if internal c.relation then () else (
    assert (regular c.relation == c.relation);
    match e with
    | App f [x; y] ->
      if c.relation = B.op_udiv || c.relation = B.op_urem then (
        assert (B.operation f [x; y] == Some (c.width, c.relation));
        assert (x == c.lhs /\ y == c.rhs))
      else assert (S.binary e == Some c)
    | _ -> ())

private let lemma_magnitude (w:pos) (x:U.uint_t w)
  : Lemma (0 <= S.magnitude w x /\ S.magnitude w x <= pow2 (w - 1) /\
           (S.magnitude w x = 0 <==> x = 0))
  = M.pow2_double_mult (w - 1)

private let lemma_encoding (w:pos) (x:int)
  : Lemma (requires -pow2 (w - 1) <= x /\ x < pow2 (w - 1))
          (ensures S.signed w (x % pow2 w) == x /\
            ((x % pow2 w >= pow2 (w - 1)) <==> x < 0) /\
            S.magnitude w (x % pow2 w) == (if x < 0 then -x else x))
  =
  M.pow2_double_mult (w - 1);
  if x < 0 then (
    M.small_mod (-x) (pow2 w);
    M.lemma_mod_sub_1 (-x) (pow2 w))
  else M.small_mod x (pow2 w)

private let lemma_nested_mod (x:nat) (a b:pos)
  : Lemma (requires a % b = 0)
          (ensures (x % a) % b == x % b)
  =
  M.euclidean_division_definition a b;
  M.nat_over_pos_is_nat a b;
  assert (a / b > 0);
  M.modulo_modulo_lemma x b (a / b)

private let lemma_nested_remainder (w:pos) (x a b:U.uint_t w)
  : Lemma (requires a <> 0 /\ b <> 0 /\ S.magnitude w a % S.magnitude w b = 0)
          (ensures S.division w B.op_srem
                     (U.to_uint_t w (S.division w B.op_srem x a)) b ==
                   S.division w B.op_srem x b)
  =
  lemma_magnitude w x;
  lemma_magnitude w a;
  lemma_magnitude w b;
  let r = S.magnitude w x % S.magnitude w a in
  M.modulo_range_lemma (S.magnitude w x) (S.magnitude w a);
  let signed_r = if x >= pow2 (w - 1) then -r else r in
  lemma_encoding w signed_r;
  M.lemma_mod_twice signed_r (pow2 w);
  lemma_nested_mod (S.magnitude w x) (S.magnitude w a) (S.magnitude w b)

private let lemma_top_remainder (m:pos) (x:nat{x < m}) (d:pos) (r:nat)
  : Lemma (requires r < d /\ d + r >= m)
          (ensures (x % d = r) <==> (x = r))
  =
  M.euclidean_division_definition x d;
  M.nat_over_pos_is_nat x d;
  M.modulo_range_lemma x d;
  if x % d = r then (
    if x / d <> 0 then (
      M.multiplication_order_lemma (x / d) 1 d;
      assert (x >= d + r);
      assert False));
  if x = r then M.small_mod x d

private let lemma_extended_value (w q:pos) (signed:bool) (x:U.uint_t w)
  : Lemma (requires w < q)
          (ensures (
            let z = (if signed then S.signed w x else x) % pow2 q in
            0 <= z /\ z < pow2 q /\
            (signed ==> (z >= pow2 (q - 1) <==> x >= pow2 (w - 1)) /\
                        S.magnitude q z == S.magnitude w x) /\
            (not signed ==> z == x)))
  =
  M.pow2_le_compat q w;
  M.modulo_range_lemma (if signed then S.signed w x else x) (pow2 q);
  if signed then (
    M.pow2_le_compat (q - 1) (w - 1);
    S.lemma_signed_bounds w x;
    lemma_encoding q (S.signed w x);
    M.pow2_double_mult (w - 1))
  else M.small_mod x (pow2 q)

private let lemma_narrow_value (w q:pos) (op:decl_kind) (x y:U.uint_t w)
  : Lemma (requires w < q /\
             (op = B.op_udiv \/ op = B.op_urem \/ op = B.op_sdiv \/ op = B.op_srem))
          (ensures (
            let signed = op = B.op_sdiv || op = B.op_srem in
            let ex = (if signed then S.signed w x else x) % pow2 q in
            let ey = (if signed then S.signed w y else y) % pow2 q in
            value q op ex ey % pow2 w == value w op x y))
  =
  let signed = op = B.op_sdiv || op = B.op_srem in
  let ex = (if signed then S.signed w x else x) % pow2 q in
  let ey = (if signed then S.signed w y else y) % pow2 q in
  lemma_extended_value w q signed x;
  lemma_extended_value w q signed y;
  M.small_mod x (pow2 w);
  M.small_mod y (pow2 w);
  M.small_mod ex (pow2 q);
  M.small_mod ey (pow2 q);
  if signed then (
    let m = S.magnitude w x in
    let n = S.magnitude w y in
    lemma_magnitude w y;
    if y <> 0 then (
      let raw = if op = B.op_sdiv then
          (if (x >= pow2 (w - 1)) <> (y >= pow2 (w - 1)) then -(m / n) else m / n)
        else (if x >= pow2 (w - 1) then -(m % n) else m % n) in
      M.pow2_modulo_modulo_lemma_1 raw w q)
    else if op = B.op_sdiv then (
      if x < pow2 (w - 1) then (
        M.pow2_multiplication_modulo_lemma_1 1 w q;
        BV.lemma_add_residues (pow2 w) (pow2 q) (-1) 0 (-1);
        M.lemma_mod_sub_0 (pow2 w))
      else M.small_mod 1 (pow2 w))
    else (
      M.pow2_modulo_modulo_lemma_1 (S.signed w x) w q;
      if x >= pow2 (w - 1) then M.lemma_mod_plus x (-1) (pow2 w)))
  else if op = B.op_udiv && y = 0 then (
    M.pow2_multiplication_modulo_lemma_1 1 w q;
    BV.lemma_add_residues (pow2 w) (pow2 q) (-1) 0 (-1);
    M.lemma_mod_sub_0 (pow2 w))
  else (
    if op = B.op_udiv then (
      M.division_propriety x y;
      M.nat_over_pos_is_nat x y)
    else if y <> 0 then M.lemma_mod_lt x y;
    M.small_mod (value w op x y) (pow2 w))

private let lemma_aliases (number:expr -> GTot int) (truth:expr -> GTot bool) (a b:expr)
  : Lemma (requires context number truth /\ D.scoped [] a /\ D.scoped [] b /\ aliases a b)
          (ensures get_sort a == get_sort b /\ get_sort a <> bool_sort /\ number a == number b)
  =
  let c = Some?.v (binary a) in
  let d = Some?.v (binary b) in
  lemma_binary number truth a c;
  lemma_binary number truth b d

private let lemma_constant (number:expr -> GTot int) (truth:expr -> GTot bool) (a b:expr)
  : Lemma (requires context number truth /\ D.scoped [] a /\ D.scoped [] b /\ constant a b)
          (ensures get_sort a == get_sort b /\ get_sort a <> bool_sort /\ number a == number b)
  =
  let c = Some?.v (binary a) in
  let w, n = Some?.v (B.numeral b) in
  let wx, x = Some?.v (B.numeral c.lhs) in
  let wy, y = Some?.v (B.numeral c.rhs) in
  lemma_binary number truth a c;
  BV.lemma_numeral_parts number truth b w n;
  BV.lemma_numeral_parts number truth c.lhs wx x;
  BV.lemma_numeral_parts number truth c.rhs wy y

private let lemma_operand (number:expr -> GTot int) (truth:expr -> GTot bool)
                          (signed:bool) (w q:pos) (e x:expr)
  : Lemma (requires context number truth /\ D.scoped [] e /\
                    get_sort e == B.bv_sort q /\ w < q /\ operand signed w e == Some x)
          (ensures D.scoped [] x /\ get_sort x == B.bv_sort w /\
            number e == (if signed then S.signed w (number x) else number x) % pow2 q)
  =
  match C.extension e with
  | Some (wide, sign, source, argument) ->
    assert (Slice.classify e == Some (wide, Slice.Extend sign source argument));
    Slice.lemma_classify e wide (Slice.Extend sign source argument)
  | None ->
    let c = Some?.v (B.concat_parts e) in
    assert (signed == false /\ c.right == x /\ c.right_width == w);
    BV.lemma_concat_parts number truth e c;
    BV.lemma_numeral_parts number truth c.left c.left_width 0;
    assert (get_sort c.right == B.bv_sort c.right_width);
    assert (number e == number x) by (FStar.Tactics.V2.smt_sync' 0 0);
    M.pow2_le_compat q w;
    M.small_mod (number x) (pow2 q)

private let lemma_value_regular (w:pos) (op:decl_kind) (x y:int)
  : Lemma (value w op x y == value w (regular op) x y) =
  assert (regular (regular op) == regular op)

private let lemma_narrowing (number:expr -> GTot int) (truth:expr -> GTot bool) (a b:expr)
  : Lemma (requires context number truth /\ D.scoped [] a /\ D.scoped [] b /\ narrowing a b)
          (ensures get_sort a == get_sort b /\ get_sort a <> bool_sort /\ number a == number b)
  =
  let s = Some?.v (B.extract_parts a) in
  let d = Some?.v (binary b) in
  let c = Some?.v (binary s.operand) in
  BV.lemma_extract_parts number truth a s;
  lemma_binary number truth s.operand c;
  lemma_binary number truth b d;
  let op = regular c.relation in
  let signed = op = B.op_sdiv || op = B.op_srem in
  lemma_operand number truth signed d.width c.width c.lhs d.lhs;
  lemma_operand number truth signed d.width c.width c.rhs d.rhs;
  lemma_narrow_value d.width c.width op (number d.lhs) (number d.rhs);
  lemma_value_regular c.width c.relation (number c.lhs) (number c.rhs);
  lemma_value_regular d.width d.relation (number d.lhs) (number d.rhs);
  assert (s.low == 0 /\ s.high + 1 == d.width /\ c.relation == d.relation);
  assert_norm (pow2 0 == 1);
  assert (number a == number s.operand % pow2 d.width) by (FStar.Tactics.V2.smt_sync' 0 0);
  assert (number a == number b) by (FStar.Tactics.V2.smt_sync' 0 0)

private let lemma_nested (number:expr -> GTot int) (truth:expr -> GTot bool) (a b:expr)
  : Lemma (requires context number truth /\ D.scoped [] a /\ D.scoped [] b /\ nested a b)
          (ensures get_sort a == get_sort b /\ get_sort a <> bool_sort /\ number a == number b)
  =
  let c = Some?.v (binary a) in
  let d = Some?.v (binary b) in
  let inner = Some?.v (binary c.lhs) in
  let w, divisor = Some?.v (B.numeral c.rhs) in
  let wi, first = Some?.v (B.numeral inner.rhs) in
  lemma_binary number truth a c;
  lemma_binary number truth b d;
  lemma_binary number truth c.lhs inner;
  BV.lemma_numeral_parts number truth c.rhs w divisor;
  BV.lemma_numeral_parts number truth inner.rhs wi first;
  M.small_mod (number inner.lhs) (pow2 w);
  M.small_mod first (pow2 w);
  M.small_mod divisor (pow2 w);
  lemma_nested_remainder w (number inner.lhs) first divisor

#push-options "--fuel 4 --ifuel 1"
private let lemma_equality_shape (e:expr) (q:E.word_equality)
  : Lemma (requires D.scoped [] e /\ E.equality_parts e == Some q)
          (ensures D.scoped [] q.left /\ D.scoped [] q.right /\
            get_sort q.left == B.bv_sort q.width /\ get_sort q.right == B.bv_sort q.width /\
            get_sort e == bool_sort /\ e == R.mk_eq_expr q.left q.right)
  =
  match e with
  | App _ [x; _] ->
    (match get_sort x with SortApp (BvSymbol _) [] -> () | _ -> ())
  | _ -> ()
#pop-options

private let lemma_equality (number:expr -> GTot int) (truth:expr -> GTot bool)
                           (e:expr) (q:E.word_equality)
  : Lemma (requires context number truth /\ D.scoped [] e /\ E.equality_parts e == Some q)
          (ensures D.scoped [] q.left /\ D.scoped [] q.right /\
            get_sort q.left == B.bv_sort q.width /\ get_sort q.right == B.bv_sort q.width /\
            get_sort e == bool_sort /\ truth e == (number q.left = number q.right))
  =
  lemma_equality_shape e q;
  BV.lemma_equality_shape q.left q.right

private let lemma_remainder_equality (number:expr -> GTot int) (truth:expr -> GTot bool)
                                    (e result:expr)
  : Lemma (requires context number truth /\ D.scoped [] e /\ remainder_equality e == Some result)
          (ensures get_sort e == bool_sort /\ get_sort result == bool_sort /\ truth e == truth result)
  =
  let q = Some?.v (E.equality_parts e) in
  lemma_equality number truth e q;
  let forward = Some? (binary q.left) && Some? (B.numeral q.right) in
  let term = if forward then q.left else q.right in
  let literal = if forward then q.right else q.left in
  let c = Some?.v (binary term) in
  let w, r = Some?.v (B.numeral literal) in
  let wd, d = Some?.v (B.numeral c.rhs) in
  lemma_binary number truth term c;
  BV.lemma_numeral_parts number truth literal w r;
  BV.lemma_numeral_parts number truth c.rhs wd d;
  assert (w == c.width /\ wd == w /\ regular c.relation == B.op_urem /\ d > 0);
  assert (number term == number c.lhs % d);
  assert (truth e == (number term = r)) by (FStar.Tactics.V2.smt_sync' 0 0);
  if r >= d then M.modulo_range_lemma (number c.lhs) d
  else (
    assert (d + r >= pow2 w /\ result == R.mk_eq_expr c.lhs (B.literal w r))
      by (FStar.Tactics.V2.smt_sync' 4 0);
    lemma_top_remainder (pow2 w) (number c.lhs) d r;
    BV.lemma_literal number truth w r;
    BV.lemma_equality_shape c.lhs (B.literal w r);
    assert (truth e == truth result) by (FStar.Tactics.V2.smt_sync' 0 0))

let lemma_check number truth a b =
  if aliases a b then lemma_aliases number truth a b
  else if constant a b then lemma_constant number truth a b
  else if constant b a then lemma_constant number truth b a
  else if remainder_equality a = Some b then lemma_remainder_equality number truth a b
  else if remainder_equality b = Some a then lemma_remainder_equality number truth b a
  else if narrowing a b then lemma_narrowing number truth a b
  else if narrowing b a then lemma_narrowing number truth b a
  else if nested a b then lemma_nested number truth a b
  else lemma_nested number truth b a
