module Z3.Bv.Signed

#set-options "--fuel 2 --ifuel 0 --z3rlimit 10"

open Z3.Ast.Syntax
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
  else (
    BV.lemma_numeral_parts number truth c.rhs w (pow2 w - 1);
    if c.relation <> B.op_sdiv then BV.lemma_literal number truth w 0
    else lemma_negation number w c.lhs)

let lemma_check (number:expr -> GTot int) (truth:expr -> GTot bool) (a b:expr)
  : Lemma (requires BV.order_model number truth /\ Linear.model number /\ model number truth /\ check a b)
          (ensures get_sort a == get_sort b /\
                   (if get_sort a = bool_sort then truth a == truth b else
                    (exists (w:pos). get_sort a == B.bv_sort w) /\ number a == number b)) =
  if order_rewrite a = Some b then lemma_order_rewrite number truth a b
  else if order_rewrite b = Some a then lemma_order_rewrite number truth b a
  else if operation_rewrite a = Some b then lemma_operation_rewrite number truth a b
  else lemma_operation_rewrite number truth b a
