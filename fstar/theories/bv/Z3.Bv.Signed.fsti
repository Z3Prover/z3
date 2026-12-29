module Z3.Bv.Signed

#set-options "--fuel 2 --ifuel 0 --z3rlimit 10"

open Z3.Ast.Syntax
open Z3.Bv.Syntax
module B = Z3.Bv.Syntax
module BV = Z3.Bv.Soundness
module D = Z3.Ast.Scope
module R = Z3.Proof.Clause
module U = FStar.UInt
module L = FStar.List.Tot
module Linear = Z3.Bv.Linear
module Sem = Z3.Bv.Semantics
module Slice = Z3.Bv.Slice

let signed (w:pos) (a:int) : int =
  if a >= pow2 (w - 1) then a - pow2 w else a

let magnitude (w:pos) (a:int) : int =
  if a >= pow2 (w - 1) then pow2 w - a else a

let division (w:pos) (op:decl_kind) (a b:U.uint_t w) : int =
  let negative_a = a >= pow2 (w - 1) in
  let negative_b = b >= pow2 (w - 1) in
  let x = magnitude w a in
  let y = magnitude w b in
  if b = 0 then
    (if op = B.op_sdiv then (if negative_a then 1 else pow2 w - 1) else a)
  else if op = B.op_sdiv then
    (if negative_a <> negative_b then -(x / y) else x / y) % pow2 w
  else
    let r = x % y in
    (if op = B.op_srem || negative_a = negative_b || r = 0 then
       (if negative_a then -r else r)
     else if negative_b then r - y else y - r) % pow2 w

let relation (op:decl_kind) (a b:int) : bool =
  if op = B.op_slt then a < b else if op = B.op_sle then a <= b
  else if op = B.op_sgt then a > b else a >= b

let comparison (e:expr) : option B.unsigned_comparison =
  match e with
  | App f [a; b] ->
    (match f.int_params, f.interp with
     | [w], Some op ->
       if w > 0 && w <= 4096 &&
          (op = B.op_slt || op = B.op_sle || op = B.op_sgt || op = B.op_sge) &&
          f.range = bool_sort && f.domain = [B.bv_sort w; B.bv_sort w] &&
          get_sort a = B.bv_sort w && get_sort b = B.bv_sort w
       then Some { B.width = w; B.relation = op; B.lhs = a; B.rhs = b } else None
     | _, _ -> None)
  | _ -> None

let binary (e:expr) : option B.unsigned_comparison =
  match e with
  | App f [a; b] ->
    (match f.int_params, f.interp with
     | [w], Some op ->
       if w > 0 && w <= 4096 &&
          (op = B.op_sdiv || op = B.op_srem || op = B.op_smod) &&
          f.range = B.bv_sort w && f.domain = [B.bv_sort w; B.bv_sort w] &&
          get_sort a = B.bv_sort w && get_sort b = B.bv_sort w
       then Some { B.width = w; B.relation = op; B.lhs = a; B.rhs = b } else None
     | _, _ -> None)
  | _ -> None

let compare (w:pos) (op:decl_kind) (a b:expr) : expr =
  App { decl_name = if op = B.op_slt then "bvslt" else if op = B.op_sle then "bvsle"
                    else if op = B.op_sgt then "bvsgt" else "bvsge";
        domain = [B.bv_sort w; B.bv_sort w]; range = bool_sort;
        interp = Some op; int_params = [w] } [a; b]

let negation (w:pos) (a:expr) : expr =
  App { decl_name = "bvneg"; domain = [B.bv_sort w]; range = B.bv_sort w;
        interp = Some B.op_neg; int_params = [w] } [a]

(* Primitive operator interpretations, independent of rewrite acceptance. *)
let model (number:expr -> GTot int) (truth:expr -> GTot bool) : prop =
  (forall (e:expr) (c:B.unsigned_comparison).
    D.scoped [] e /\ comparison e == Some c ==>
    truth e == relation c.relation (signed c.width (number c.lhs)) (signed c.width (number c.rhs))) /\
  (forall (e:expr) (c:B.unsigned_comparison).
    D.scoped [] e /\ binary e == Some c ==>
    number e == division c.width c.relation
      (U.to_uint_t c.width (number c.lhs)) (U.to_uint_t c.width (number c.rhs)))

let order_rewrite (e:expr) : option expr =
  match comparison e with
  | None -> None
  | Some c ->
    let w = c.width in
    let strict = c.relation = B.op_slt || c.relation = B.op_sgt in
    let greater = c.relation = B.op_sgt || c.relation = B.op_sge in
    let a = if greater then c.rhs else c.lhs in
    let b = if greater then c.lhs else c.rhs in
    let minimum = pow2 (w - 1) in
    let maximum = minimum - 1 in
    if a = b then Some (if strict then R.false_expr else R.true_expr)
    else match B.numeral a, B.numeral b with
    | Some (wa, x), Some (wb, y) ->
      if wa = w && wb = w then
        Some (if (if strict then signed w x < signed w y else signed w x <= signed w y)
              then R.true_expr else R.false_expr)
      else None
    | _, _ ->
      if not strict && (B.numeral a = Some (w, minimum) || B.numeral b = Some (w, maximum))
      then Some R.true_expr
      else if strict && (B.numeral b = Some (w, minimum) || B.numeral a = Some (w, maximum))
      then Some R.false_expr
      else if not strict && (B.numeral b = Some (w, minimum) || B.numeral a = Some (w, maximum))
      then Some (R.mk_eq_expr a b)
      else if strict then Some (R.mk_not_expr (compare w B.op_sle b a))
      else if greater then Some (compare w B.op_sle a b)
      else None

let operation_rewrite (e:expr) : option expr =
  match binary e with
  | None -> None
  | Some c ->
    let w = c.width in
    match B.numeral c.lhs, B.numeral c.rhs with
    | Some (wa, a), Some (wb, b) ->
      if wa = w && wb = w then
        Some (B.literal w (division w c.relation (U.to_uint_t w a) (U.to_uint_t w b)))
      else None
    | _, divisor ->
      if divisor = Some (w, 1) && w > 1 then
        Some (if c.relation = B.op_sdiv then c.lhs else B.literal w 0)
      else if divisor = Some (w, pow2 w - 1) then
        Some (if c.relation = B.op_sdiv then
          negation w c.lhs
          else B.literal w 0)
      else if c.relation <> B.op_sdiv && B.numeral c.lhs = Some (w, 0)
      then Some (B.literal w 0)
      else if divisor = Some (w, 0) && c.relation <> B.op_sdiv then Some c.lhs
      else None

let concat_rewrite (e:expr) : option expr =
  match comparison e with
  | Some c ->
    if c.relation <> B.op_sle then None else
    (match B.concat_parts c.lhs, B.concat_parts c.rhs with
     | Some a, Some b ->
       if a.left_width <> b.left_width || a.right_width <> b.right_width then None
       else if a.left = b.left then
         Some (B.unsigned a.right_width B.op_ule a.right b.right)
       else if a.right = b.right then
         Some (compare a.left_width B.op_sle a.left b.left)
       else None
     | _, _ -> None)
  | None -> None

let operation_normal_form (e:expr) : option expr =
  match operation_rewrite e with
  | Some r -> Some r
  | None -> B.division_rewrite e

let common_normal_form (a b:expr) : bool =
  match operation_normal_form a with
  | Some r -> operation_normal_form b = Some r
  | None -> false

let zero_division_ite (a b:expr) : bool =
  match binary a, B.ite_parts b with
  | Some c, Some (guard, t, u) ->
    c.relation = B.op_sdiv && B.numeral c.rhs = Some (c.width, 0) &&
    B.numeral t = Some (c.width, 1) &&
    B.numeral u = Some (c.width, pow2 c.width - 1) &&
    (match Slice.bit_test guard with
     | Some p -> p.Slice.width = c.width && p.Slice.index = c.width - 1 &&
                 p.Slice.argument = c.lhs
     | None -> false)
  | _, _ -> false

let check (a b:expr) : bool =
  D.scoped [] a && D.scoped [] b &&
  (order_rewrite a = Some b || order_rewrite b = Some a ||
   concat_rewrite a = Some b || concat_rewrite b = Some a ||
   operation_rewrite a = Some b || operation_rewrite b = Some a ||
   zero_division_ite a b || zero_division_ite b a ||
   common_normal_form a b)

val lemma_signed_interpretation (w:pos) (a:U.uint_t w)
  : Lemma (signed w a == Sem.to_int_signed a)

val lemma_signed_bounds (w:pos) (a:U.uint_t w)
  : Lemma (-pow2 (w - 1) <= signed w a /\ signed w a < pow2 (w - 1))

val lemma_signed_injective (w:pos) (a b:U.uint_t w)
  : Lemma ((signed w a = signed w b) <==> (a = b))

val lemma_signed_concat (m n:pos) (a:U.uint_t m) (b:U.uint_t n)
    (c:U.uint_t (m+n){c == a * pow2 n + b})
  : Lemma (signed (m+n) c == signed m a * pow2 n + b)

val lemma_order_rewrite (number:expr -> GTot int) (truth:expr -> GTot bool) (e result:expr)
  : Lemma (requires BV.order_model number truth /\ model number truth /\
                    D.scoped [] e /\ order_rewrite e == Some result)
          (ensures D.scoped [] result /\ get_sort e == bool_sort /\
                   get_sort result == bool_sort /\ truth e == truth result)

val lemma_concat_rewrite (number:expr -> GTot int) (truth:expr -> GTot bool) (e result:expr)
  : Lemma (requires BV.order_model number truth /\ model number truth /\
                    D.scoped [] e /\ concat_rewrite e == Some result)
          (ensures D.scoped [] result /\ get_sort e == bool_sort /\
                   get_sort result == bool_sort /\ truth e == truth result)

val lemma_operation_rewrite (number:expr -> GTot int) (truth:expr -> GTot bool) (e result:expr)
  : Lemma (requires BV.order_model number truth /\ Linear.model number /\ model number truth /\
                    D.scoped [] e /\ operation_rewrite e == Some result)
          (ensures D.scoped [] result /\ get_sort e == get_sort result /\
                   (exists (w:pos). get_sort e == B.bv_sort w) /\ number e == number result)

val lemma_zero_division_ite (number:expr -> GTot int) (truth:expr -> GTot bool) (a b:expr)
  : Lemma (requires BV.order_model number truth /\ BV.choice_model number truth /\
                    Slice.guard_model number truth /\ model number truth /\
                    D.scoped [] a /\ D.scoped [] b /\ zero_division_ite a b)
          (ensures get_sort a == get_sort b /\
                   (exists (w:pos). get_sort a == B.bv_sort w) /\ number a == number b)

val lemma_check (number:expr -> GTot int) (truth:expr -> GTot bool) (a b:expr)
  : Lemma (requires BV.order_model number truth /\ BV.division_model number /\
                    BV.choice_model number truth /\ Slice.guard_model number truth /\
                    Linear.model number /\ model number truth /\ check a b)
          (ensures get_sort a == get_sort b /\
                   (if get_sort a = bool_sort then truth a == truth b else
                    (exists (w:pos). get_sort a == B.bv_sort w) /\ number a == number b))
