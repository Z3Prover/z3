module Z3.Bv.Division

#set-options "--fuel 2 --ifuel 0 --z3rlimit 10 --smtencoding.nl_arith_repr native"

open Z3.Ast.Syntax
open Z3.Bv.Equality
open Z3.Bv.Syntax
module B = Z3.Bv.Syntax
module BV = Z3.Bv.Soundness
module C = Z3.Bv.Conversion
module D = Z3.Ast.Scope
module E = Z3.Bv.Equality
module R = Z3.Proof.Clause
module S = Z3.Bv.Signed
module U = FStar.UInt

let internal (op:decl_kind) : bool =
  op = B.op_udiv_i || op = B.op_urem_i || op = B.op_sdiv_i ||
  op = B.op_srem_i || op = B.op_smod_i

let regular (op:decl_kind) : decl_kind =
  if op = B.op_udiv_i then B.op_udiv else if op = B.op_urem_i then B.op_urem
  else if op = B.op_sdiv_i then B.op_sdiv else if op = B.op_srem_i then B.op_srem
  else if op = B.op_smod_i then B.op_smod else op

let binary (e:expr) : option B.unsigned_comparison =
  match e with
  | App f [x; y] ->
    (match f.int_params, f.interp with
     | [w], Some op ->
       if w > 0 && w <= 4096 &&
          (internal op || op = B.op_udiv || op = B.op_urem ||
           op = B.op_sdiv || op = B.op_srem || op = B.op_smod) &&
          f.range = B.bv_sort w && f.domain = [B.bv_sort w; B.bv_sort w] &&
          get_sort x = B.bv_sort w && get_sort y = B.bv_sort w
       then Some { B.width = w; B.relation = op; B.lhs = x; B.rhs = y }
       else None
     | _, _ -> None)
  | _ -> None

let value (w:pos) (op:decl_kind) (x y:int) : int =
  let op = regular op in
  if op = B.op_udiv then (if y = 0 then pow2 w - 1 else x / y)
  else if op = B.op_urem then (if y = 0 then x else x % y)
  else S.division w op (U.to_uint_t w x) (U.to_uint_t w y)

(* Only the five genuine internal operators receive these primitive meanings. *)
let model (number:expr -> GTot int) : prop =
  forall (e:expr) (c:B.unsigned_comparison).
    D.scoped [] e /\ binary e == Some c /\ internal c.relation ==>
    number e == value c.width c.relation (number c.lhs) (number c.rhs)

let context (number:expr -> GTot int) (truth:expr -> GTot bool) : prop =
  BV.order_model number truth /\ BV.division_model number /\
  S.model number truth /\ C.model number truth /\ model number

let application (w:pos) (op:decl_kind) (x y:expr) : expr =
  App { decl_name =
          if op = B.op_udiv_i then "bvudiv_i" else if op = B.op_urem_i then "bvurem_i"
          else if op = B.op_sdiv_i then "bvsdiv_i" else if op = B.op_srem_i then "bvsrem_i"
          else if op = B.op_smod_i then "bvsmod_i" else if op = B.op_udiv then "bvudiv"
          else if op = B.op_urem then "bvurem" else if op = B.op_sdiv then "bvsdiv"
          else if op = B.op_srem then "bvsrem" else "bvsmod";
        domain = [B.bv_sort w; B.bv_sort w]; range = B.bv_sort w;
        interp = Some op; int_params = [w] } [x; y]

let aliases (a b:expr) : bool =
  match binary a, binary b with
  | Some c, Some d ->
    c.width = d.width && regular c.relation = regular d.relation &&
    c.lhs = d.lhs && c.rhs = d.rhs
  | _, _ -> false

let constant (a b:expr) : bool =
  match binary a, B.numeral b with
  | Some c, Some (w, n) ->
    (match B.numeral c.lhs, B.numeral c.rhs with
     | Some (wx, x), Some (wy, y) ->
       c.width = w && wx = w && wy = w && n = value w c.relation x y
     | _, _ -> false)
  | _, _ -> false

let remainder_equality (e:expr) : option expr =
  match E.equality_parts e with
  | None -> None
  | Some q ->
    let pair = match binary q.left, B.numeral q.right with
      | Some c, Some (w, r) -> Some (c, w, r)
      | _, _ -> (match binary q.right, B.numeral q.left with
        | Some c, Some (w, r) -> Some (c, w, r) | _, _ -> None) in
    (match pair with
     | Some (c, w, r) ->
       if c.width <> w || regular c.relation <> B.op_urem then None
       else (match B.numeral c.rhs with
         | Some (wd, d) ->
           if wd <> w || d = 0 then None
           else if r >= d then Some R.false_expr
           else if d + r >= pow2 w then Some (R.mk_eq_expr c.lhs (B.literal w r))
           else None
         | None -> None)
     | None -> None)

let operand (signed:bool) (w:pos) (e:expr) : option expr =
  match C.extension e with
  | Some (_, sign, source, x) ->
    if source = w && sign = signed then Some x else None
  | None ->
    if signed then None else
    (match B.concat_parts e with
     | Some c ->
       if c.right_width = w && B.numeral c.left = Some (c.left_width, 0)
       then Some c.right else None
     | None -> None)

let narrowing (a b:expr) : bool =
  match B.extract_parts a, binary b with
  | Some s, Some d ->
    (match binary s.operand with
     | Some c ->
       let op = regular c.relation in
       let signed = op = B.op_sdiv || op = B.op_srem in
       internal c.relation && c.relation = d.relation &&
       (signed || op = B.op_udiv || op = B.op_urem) &&
       s.low = 0 && s.high + 1 = d.width && d.width < c.width &&
       operand signed d.width c.lhs = Some d.lhs &&
       operand signed d.width c.rhs = Some d.rhs
     | None -> false)
  | _, _ -> false

let nested (a b:expr) : bool =
  match binary a, binary b with
  | Some c, Some d ->
    if c.width <> d.width || regular c.relation <> B.op_srem ||
       regular d.relation <> B.op_srem || c.rhs <> d.rhs then false
    else (match binary c.lhs, B.numeral c.rhs with
      | Some inner, Some (w, divisor) ->
        if inner.width <> c.width || regular inner.relation <> B.op_srem ||
           inner.lhs <> d.lhs || w <> c.width || divisor = 0 then false
        else (match B.numeral inner.rhs with
          | Some (wi, first) ->
            if wi <> w || first = 0 then false else
            let m = S.magnitude w divisor in
            m > 0 && S.magnitude w first % m = 0
          | None -> false)
      | _, _ -> false)
  | _, _ -> false

let check (a b:expr) : bool =
  Some? (expression_budget 512 a) && Some? (expression_budget 512 b) &&
  D.scoped [] a && D.scoped [] b &&
  (get_sort a = bool_sort ||
   (match get_sort a with SortApp (BvSymbol w) [] -> w > 0 && w <= 4096 | _ -> false)) &&
  (aliases a b || constant a b || constant b a ||
   remainder_equality a = Some b || remainder_equality b = Some a ||
   narrowing a b || narrowing b a || nested a b || nested b a)

val lemma_check (number:expr -> GTot int) (truth:expr -> GTot bool) (a b:expr)
  : Lemma (requires context number truth /\ check a b)
          (ensures get_sort a == get_sort b /\
            (if get_sort a = bool_sort then truth a == truth b else number a == number b))
