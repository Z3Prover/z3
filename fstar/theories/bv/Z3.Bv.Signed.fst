module Z3.Bv.Signed

#set-options "--fuel 2 --ifuel 0 --z3rlimit 10"

open Z3.Ast.Syntax
open Z3.Bv.Syntax
module B = Z3.Bv.Syntax
module BV = Z3.Bv.Soundness
module D = Z3.Ast.Scope
module R = Z3.Proof.Clause
module U = FStar.UInt
module M = FStar.Math.Lemmas
module Linear = Z3.Bv.Linear
module Sem = Z3.Bv.Semantics

let lemma_signed_interpretation (w:pos) (a:U.uint_t w)
  : Lemma (signed w a == Sem.to_int_signed a) = ()

#push-options "--fuel 0 --ifuel 0 --using_facts_from 'Prims FStar.UInt FStar.Math.Lemmas Z3.Bv.Signed.signed'"
let lemma_signed_bounds (w:pos) (a:U.uint_t w)
  : Lemma (-pow2 (w - 1) <= signed w a /\ signed w a < pow2 (w - 1)) =
  M.pow2_plus 1 (w - 1);
  assert_norm (pow2 1 == 2)

let lemma_signed_injective (w:pos) (a b:U.uint_t w)
  : Lemma ((signed w a = signed w b) <==> (a = b)) =
  lemma_signed_bounds w a;
  lemma_signed_bounds w b

let lemma_signed_concat (m n:pos) (a:U.uint_t m) (b:U.uint_t n)
    (c:U.uint_t (m+n){c == a * pow2 n + b})
  : Lemma (signed (m+n) c == signed m a * pow2 n + b) =
  M.pow2_plus m n;
  M.pow2_plus (m-1) n;
  if a < pow2 (m-1) then
    M.lemma_mult_le_right (pow2 n) a (pow2 (m-1)-1)
  else
    M.lemma_mult_le_right (pow2 n) (pow2 (m-1)) a

private let lemma_common_prefix (m n:pos) (a:U.uint_t m) (x y:U.uint_t n)
    (p:U.uint_t (m+n){p == a * pow2 n + x})
    (q:U.uint_t (m+n){q == a * pow2 n + y})
  : Lemma ((signed (m+n) p <= signed (m+n) q) == (x <= y)) =
  lemma_signed_concat m n a x p;
  lemma_signed_concat m n a y q

private let lemma_common_postfix (m n:pos) (a b:U.uint_t m) (x:U.uint_t n)
    (p:U.uint_t (m+n){p == a * pow2 n + x})
    (q:U.uint_t (m+n){q == b * pow2 n + x})
  : Lemma ((signed (m+n) p <= signed (m+n) q) == (signed m a <= signed m b)) =
  lemma_signed_concat m n a x p;
  lemma_signed_concat m n b x q;
  if signed m a <= signed m b then
    M.lemma_mult_le_right (pow2 n) (signed m a) (signed m b)
  else
    M.lemma_mult_lt_right (pow2 n) (signed m b) (signed m a)
#pop-options

#push-options "--fuel 0 --ifuel 0 --using_facts_from 'Prims FStar.UInt Z3.Bv.Signed.signed'"
private let lemma_endpoints (w:pos) (a b:U.uint_t w)
  : Lemma (
      ((a = pow2 (w - 1) \/ b = pow2 (w - 1) - 1) ==> signed w a <= signed w b) /\
      ((b = pow2 (w - 1) \/ a = pow2 (w - 1) - 1) ==>
        not (signed w a < signed w b) /\ ((signed w a <= signed w b) == (a = b)))) =
  lemma_signed_bounds w a;
  lemma_signed_bounds w b;
  lemma_signed_injective w a b;
  M.pow2_plus 1 (w - 1);
  assert_norm (pow2 1 == 2)
#pop-options

#push-options "--fuel 3 --ifuel 1"
private let lemma_parts (e:expr) (c:B.unsigned_comparison) (word:bool)
  : Lemma (requires D.scoped [] e /\ (if word then binary e else comparison e) == Some c)
          (ensures c.width <= 4096 /\ D.scoped [] c.lhs /\ D.scoped [] c.rhs /\
                   get_sort c.lhs == B.bv_sort c.width /\ get_sort c.rhs == B.bv_sort c.width /\
                   get_sort e == (if word then B.bv_sort c.width else bool_sort) /\
                   (if word then c.relation = B.op_sdiv \/ c.relation = B.op_srem \/ c.relation = B.op_smod
                    else c.relation = B.op_slt \/ c.relation = B.op_sle \/
                         c.relation = B.op_sgt \/ c.relation = B.op_sge)) =
  match e with App _ [a; b] -> () | _ -> ()

private let lemma_compare_shape (w:pos) (op:decl_kind) (a b:expr)
  : Lemma (requires w <= 4096 /\ (op = B.op_sle) /\ D.scoped [] a /\ D.scoped [] b /\
                    get_sort a == B.bv_sort w /\ get_sort b == B.bv_sort w)
          (ensures D.scoped [] (compare w op a b) /\ get_sort (compare w op a b) == bool_sort /\
                   comparison (compare w op a b) ==
                     Some { B.width = w; B.relation = op; B.lhs = a; B.rhs = b }) =
  assert (sort_eq (B.bv_sort w) (B.bv_sort w));
  assert (sorts_match [a; b] [B.bv_sort w; B.bv_sort w]);
  assert (D.scoped_args [] [a; b])

private let lemma_equality_shape (w:pos) (a b:expr)
  : Lemma (requires D.scoped [] a /\ D.scoped [] b /\
                    get_sort a == B.bv_sort w /\ get_sort b == B.bv_sort w)
          (ensures D.scoped [] (R.mk_eq_expr a b) /\ get_sort (R.mk_eq_expr a b) == bool_sort) =
  assert (sort_eq (B.bv_sort w) (B.bv_sort w));
  assert (sorts_match [a; b] [B.bv_sort w; B.bv_sort w]);
  assert (D.scoped_args [] [a; b])
#pop-options

private let lemma_comparison_value (number:expr -> GTot int) (truth:expr -> GTot bool)
                                   (e:expr) (c:B.unsigned_comparison)
  : Lemma (requires model number truth /\ D.scoped [] e /\ comparison e == Some c)
          (ensures truth e == relation c.relation (signed c.width (number c.lhs))
                                                 (signed c.width (number c.rhs))) = ()

let lemma_order_rewrite (number:expr -> GTot int) (truth:expr -> GTot bool) (e result:expr)
  : Lemma (requires BV.order_model number truth /\ model number truth /\
                    D.scoped [] e /\ order_rewrite e == Some result)
          (ensures D.scoped [] result /\ get_sort e == bool_sort /\
                   get_sort result == bool_sort /\ truth e == truth result) =
  let c = Some?.v (comparison e) in
  let w = c.width in
  lemma_parts e c false;
  lemma_comparison_value number truth e c;
  let strict = c.relation = B.op_slt || c.relation = B.op_sgt in
  let greater = c.relation = B.op_sgt || c.relation = B.op_sge in
  let a = if greater then c.rhs else c.lhs in
  let b = if greater then c.lhs else c.rhs in
  assert (truth e == (if strict then signed w (number a) < signed w (number b)
                     else signed w (number a) <= signed w (number b)));
  lemma_endpoints w (number a) (number b);
  (match B.numeral a with
   | Some (q, n) -> BV.lemma_numeral_parts number truth a q n
   | None -> ());
  (match B.numeral b with
   | Some (q, n) -> BV.lemma_numeral_parts number truth b q n
   | None -> ());
  if a = b then ()
  else if Some? (B.numeral a) && Some? (B.numeral b) then (
    let wa, x = Some?.v (B.numeral a) in
    let wb, y = Some?.v (B.numeral b) in
    BV.lemma_numeral_parts number truth a wa x;
    BV.lemma_numeral_parts number truth b wb y;
    assert (wa == w /\ wb == w);
    assert (result == (if (if strict then signed w x < signed w y else signed w x <= signed w y)
                       then R.true_expr else R.false_expr)))
  else if not strict && (B.numeral a = Some (w, pow2 (w - 1)) ||
                         B.numeral b = Some (w, pow2 (w - 1) - 1)) then ()
  else if strict && (B.numeral b = Some (w, pow2 (w - 1)) ||
                    B.numeral a = Some (w, pow2 (w - 1) - 1)) then ()
  else if not strict && (B.numeral b = Some (w, pow2 (w - 1)) ||
                        B.numeral a = Some (w, pow2 (w - 1) - 1)) then (
    lemma_equality_shape w a b;
    assert (result == R.mk_eq_expr a b);
    assert (truth result == (number a = number b)))
  else if strict then (
    let reversed = compare w B.op_sle b a in
    lemma_compare_shape w B.op_sle b a;
    lemma_comparison_value number truth reversed
      { B.width = w; B.relation = B.op_sle; B.lhs = b; B.rhs = a };
    assert (result == R.mk_not_expr reversed);
    assert (truth reversed == (signed w (number b) <= signed w (number a)));
    BV.lemma_boolean_app R.not_decl [reversed])
  else (
    lemma_compare_shape w B.op_sle a b;
    lemma_comparison_value number truth (compare w B.op_sle a b)
      { B.width = w; B.relation = B.op_sle; B.lhs = a; B.rhs = b };
    assert (result == compare w B.op_sle a b))

#push-options "--fuel 3 --ifuel 1"
let lemma_concat_rewrite (number:expr -> GTot int) (truth:expr -> GTot bool) (e result:expr)
  : Lemma (requires BV.order_model number truth /\ model number truth /\
                    D.scoped [] e /\ concat_rewrite e == Some result)
          (ensures D.scoped [] result /\ get_sort e == bool_sort /\
                   get_sort result == bool_sort /\ truth e == truth result) =
  let c = Some?.v (comparison e) in
  lemma_parts e c false;
  lemma_comparison_value number truth e c;
  let a = Some?.v (B.concat_parts c.lhs) in
  let b = Some?.v (B.concat_parts c.rhs) in
  BV.lemma_concat_parts number truth c.lhs a;
  BV.lemma_concat_parts number truth c.rhs b;
  let m = a.left_width in let n = a.right_width in
  assert (c.width == m+n /\ m == b.left_width /\ n == b.right_width);
  if a.left = b.left then (
    lemma_common_prefix m n (number a.left) (number a.right) (number b.right)
      (number c.lhs) (number c.rhs);
    BV.lemma_unsigned_shape n B.op_ule a.right b.right;
    BV.lemma_unsigned_parts number truth result
      { B.width=n; B.relation=B.op_ule; B.lhs=a.right; B.rhs=b.right })
  else (
    lemma_common_postfix m n (number a.left) (number b.left) (number a.right)
      (number c.lhs) (number c.rhs);
    lemma_compare_shape m B.op_sle a.left b.left;
    lemma_comparison_value number truth result
      { B.width=m; B.relation=B.op_sle; B.lhs=a.left; B.rhs=b.left })
#pop-options

#push-options "--fuel 0 --ifuel 0 --using_facts_from 'Prims FStar.UInt Z3.Bv.Signed.division Z3.Bv.Signed.magnitude Z3.Bv.Syntax.op_sdiv Z3.Bv.Syntax.op_srem'"
private let lemma_division_range (w:pos) (op:decl_kind) (a b:U.uint_t w)
  : Lemma (0 <= division w op a b /\ division w op a b < pow2 w) =
  M.pow2_plus 1 (w - 1);
  assert_norm (pow2 1 == 2)

private let lemma_division_units (w:pos) (op:decl_kind) (a:U.uint_t w)
  : Lemma (
      division w op a 0 == (if op = B.op_sdiv then
        (if a >= pow2 (w - 1) then 1 else pow2 w - 1) else a) /\
      (w > 1 ==> division w op a (U.to_uint_t w 1) == (if op = B.op_sdiv then a else 0)) /\
      division w op a (U.ones w) == (if op = B.op_sdiv then (-a) % pow2 w else 0)) =
  M.pow2_plus 1 (w - 1);
  assert_norm (pow2 1 == 2);
  M.small_mod 1 (pow2 w);
  M.small_mod a (pow2 w);
  M.lemma_mod_plus (-a) 1 (pow2 w);
  M.lemma_mod_plus a (-1) (pow2 w)

private let lemma_zero_dividend (w:pos) (op:decl_kind) (b:U.uint_t w)
  : Lemma (op <> B.op_sdiv ==> division w op 0 b == 0) =
  M.pow2_plus 1 (w-1);
  assert_norm (pow2 1 == 2)
#pop-options

private let lemma_negation (number:expr -> GTot int) (w:pos) (a:expr)
  : Lemma (requires Linear.model number /\ w <= 4096 /\ D.scoped [] a /\ get_sort a == B.bv_sort w)
          (ensures D.scoped [] (negation w a) /\ get_sort (negation w a) == B.bv_sort w /\
                   number (negation w a) == (-number a) % pow2 w) =
  assert (sort_eq (B.bv_sort w) (B.bv_sort w));
  assert (D.scoped_args [] [a]);
  match negation w a with
  | App f args -> Linear.lemma_application number f args w Linear.Neg
  | _ -> ()

let lemma_operation_rewrite (number:expr -> GTot int) (truth:expr -> GTot bool) (e result:expr)
  : Lemma (requires BV.order_model number truth /\ Linear.model number /\ model number truth /\
                    D.scoped [] e /\ operation_rewrite e == Some result)
          (ensures D.scoped [] result /\ get_sort e == get_sort result /\
                   (exists (w:pos). get_sort e == B.bv_sort w) /\ number e == number result) =
  let c = Some?.v (binary e) in
  let w = c.width in
  lemma_parts e c true;
  M.small_mod (number c.lhs) (pow2 w);
  M.small_mod (number c.rhs) (pow2 w);
  (match B.numeral c.lhs with
   | Some (q, n) -> BV.lemma_numeral_parts number truth c.lhs q n
   | None -> ());
  (match B.numeral c.rhs with
   | Some (q, n) -> BV.lemma_numeral_parts number truth c.rhs q n
   | None -> ());
  assert (number e == division w c.relation (number c.lhs) (number c.rhs));
  lemma_division_units w c.relation (number c.lhs);
  if Some? (B.numeral c.lhs) && Some? (B.numeral c.rhs) then (
    let wa, a = Some?.v (B.numeral c.lhs) in
    let wb, b = Some?.v (B.numeral c.rhs) in
    BV.lemma_numeral_parts number truth c.lhs wa a;
    BV.lemma_numeral_parts number truth c.rhs wb b;
    assert (wa == w /\ wb == w);
    lemma_division_range w c.relation a b;
    assert (result == B.literal w (division w c.relation a b));
    BV.lemma_literal number truth w (division w c.relation a b))
  else if B.numeral c.rhs = Some (w, 0) then ()
  else if B.numeral c.rhs = Some (w, 1) && w > 1 then (
    BV.lemma_numeral_parts number truth c.rhs w 1;
    if c.relation <> B.op_sdiv then BV.lemma_literal number truth w 0)
  else if c.relation <> B.op_sdiv && B.numeral c.lhs = Some (w, 0) then (
    BV.lemma_numeral_parts number truth c.lhs w 0;
    lemma_zero_dividend w c.relation (number c.rhs);
    BV.lemma_literal number truth w 0)
  else (
    BV.lemma_numeral_parts number truth c.rhs w (pow2 w - 1);
    if c.relation <> B.op_sdiv then BV.lemma_literal number truth w 0
    else lemma_negation number w c.lhs)

private let lemma_operation_normal_form (number:expr -> GTot int) (truth:expr -> GTot bool)
    (e result:expr)
  : Lemma (requires BV.order_model number truth /\ BV.division_model number /\
                    Linear.model number /\ model number truth /\
                    D.scoped [] e /\ operation_normal_form e == Some result)
          (ensures D.scoped [] result /\ get_sort e == get_sort result /\
                   (exists (w:pos). get_sort e == B.bv_sort w) /\ number e == number result) =
  if Some? (operation_rewrite e) then lemma_operation_rewrite number truth e result
  else BV.lemma_division_rewrite number truth e result

#push-options "--fuel 1 --ifuel 0 --z3rlimit 10 --using_facts_from 'Prims FStar.UInt FStar.Math.Lemmas Z3.Bv.Bitwise.bit'"
private let lemma_sign_bit (w:pos) (a:U.uint_t w)
  : Lemma (Z3.Bv.Bitwise.bit a (w-1) == (a >= pow2 (w-1))) =
  M.pow2_plus 1 (w-1);
  assert_norm (pow2 1 == 2);
  if a < pow2 (w-1) then M.small_div a (pow2 (w-1))
  else (
    M.small_div (a - pow2 (w-1)) (pow2 (w-1));
    M.lemma_div_plus (a - pow2 (w-1)) 1 (pow2 (w-1)))
#pop-options

#push-options "--fuel 3 --ifuel 0 --z3rlimit 10"
let lemma_zero_division_ite (number:expr -> GTot int) (truth:expr -> GTot bool) (a b:expr)
  : Lemma (requires BV.order_model number truth /\ BV.choice_model number truth /\
                    Slice.guard_model number truth /\ model number truth /\
                    D.scoped [] a /\ D.scoped [] b /\ zero_division_ite a b)
          (ensures get_sort a == get_sort b /\
                   (exists (w:pos). get_sort a == B.bv_sort w) /\ number a == number b) =
  let c = Some?.v (binary a) in
  let guard, t, u = Some?.v (B.ite_parts b) in
  let p = Some?.v (Slice.bit_test guard) in
  lemma_parts a c true;
  BV.lemma_ite_parts b guard t u;
  Slice.lemma_bit_test guard p;
  BV.lemma_numeral_parts number truth c.rhs c.width 0;
  BV.lemma_numeral_parts number truth t c.width 1;
  BV.lemma_numeral_parts number truth u c.width (pow2 c.width - 1);
  assert (0 <= number c.lhs /\ number c.lhs < pow2 c.width);
  M.small_mod (number c.lhs) (pow2 c.width);
  M.small_mod 0 (pow2 c.width);
  assert (U.to_uint_t c.width (number c.lhs) == number c.lhs /\
          U.to_uint_t c.width 0 == 0);
  lemma_sign_bit c.width (number c.lhs);
  lemma_division_units c.width B.op_sdiv (number c.lhs);
  assert (truth guard == (number c.lhs >= pow2 (c.width - 1)));
  assert (number a == division c.width B.op_sdiv
    (U.to_uint_t c.width (number c.lhs)) (U.to_uint_t c.width 0));
  assert (number b == (if truth guard then 1 else pow2 c.width - 1))
#pop-options

#push-options "--fuel 1 --ifuel 0 --using_facts_from 'Prims FStar Z3.Ast.Syntax Z3.Bv.Signed.check Z3.Bv.Signed.common_normal_form Z3.Bv.Syntax.bv_sort'"
let lemma_check (number:expr -> GTot int) (truth:expr -> GTot bool) (a b:expr)
  : Lemma (requires BV.order_model number truth /\ BV.division_model number /\
                    BV.choice_model number truth /\ Slice.guard_model number truth /\
                    Linear.model number /\ model number truth /\ check a b)
          (ensures get_sort a == get_sort b /\
                   (if get_sort a = bool_sort then truth a == truth b else
                    (exists (w:pos). get_sort a == B.bv_sort w) /\ number a == number b)) =
  if order_rewrite a = Some b then lemma_order_rewrite number truth a b
  else if order_rewrite b = Some a then lemma_order_rewrite number truth b a
  else if concat_rewrite a = Some b then lemma_concat_rewrite number truth a b
  else if concat_rewrite b = Some a then lemma_concat_rewrite number truth b a
  else if operation_rewrite a = Some b then lemma_operation_rewrite number truth a b
  else if operation_rewrite b = Some a then lemma_operation_rewrite number truth b a
  else if zero_division_ite a b then lemma_zero_division_ite number truth a b
  else if zero_division_ite b a then lemma_zero_division_ite number truth b a
  else (
    assert (common_normal_form a b);
    match operation_normal_form a with
    | None -> ()
    | Some result ->
      lemma_operation_normal_form number truth a result;
      lemma_operation_normal_form number truth b result)
#pop-options
