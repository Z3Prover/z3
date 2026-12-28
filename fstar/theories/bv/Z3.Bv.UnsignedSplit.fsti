module Z3.Bv.UnsignedSplit

#set-options "--fuel 3 --ifuel 1 --z3rlimit 10 --smtencoding.nl_arith_repr native"

open Z3.Ast.Syntax
module B = Z3.Bv.Syntax
module BV = Z3.Bv.Soundness
module D = Z3.Ast.Scope
module R = Z3.Proof.Clause
module BS = Z3.Bool.Syntax

let implies_decl : func_decl = BS.boolean_implies_decl

let model (number:expr -> GTot int) (truth:expr -> GTot bool) : prop =
  BV.order_model number truth

type partition = {
  width:pos;
  low_width:m:pos{m < width};
  bounded_left:bool;
  left:expr;
  right:expr
}

let zero_prefix_width (e:expr) : option pos =
  match B.concat_parts e with
  | Some c ->
    if B.numeral c.left = Some (c.left_width, 0) then Some c.right_width else None
  | None -> None

let classify (e:expr) : option partition =
  match B.unsigned_parts e with
  | Some c ->
    if c.relation <> B.op_ule then None
    else (match zero_prefix_width c.rhs with
    | Some m ->
      if m < c.width then
        Some { width = c.width; low_width = m; bounded_left = false; left = c.lhs; right = c.rhs }
      else None
    | None ->
      (match zero_prefix_width c.lhs with
       | Some m ->
         if m < c.width then
           Some { width = c.width; low_width = m; bounded_left = true; left = c.lhs; right = c.rhs }
         else None
       | None ->
         (match B.numeral c.lhs with
          | Some (w, n) ->
            if w <> c.width then None
            else let m = B.needed_width w n in
              if m < w then
                Some { width = w; low_width = m; bounded_left = true; left = c.lhs; right = c.rhs }
              else None
          | None -> None)))
  | None -> None

let formula (p:partition) : expr =
  let x = if p.bounded_left then p.right else p.left in
  let upper = B.order_slice p.width (p.width - 1) p.low_width x in
  let guard = R.mk_eq_expr upper (B.literal (p.width - p.low_width) 0) in
  let lower = B.unsigned p.low_width B.op_ule
    (B.order_slice p.width (p.low_width - 1) 0 p.left)
    (B.order_slice p.width (p.low_width - 1) 0 p.right) in
  if p.bounded_left then App implies_decl [guard; lower]
  else App (R.and_decl [guard; lower]) [guard; lower]

let rewrite (e:expr) : option expr =
  match classify e with Some p -> Some (formula p) | None -> None

let check (a b:expr) : bool =
  Some? (expression_budget 512 a) && Some? (expression_budget 512 b) &&
  D.scoped [] a && D.scoped [] b &&
  (rewrite a = Some b || rewrite b = Some a)

val lemma_numeric (width:pos) (m:pos{m < width}) (x:nat{x < pow2 width}) (y:nat{y < pow2 m})
  : Lemma (((x <= y) == ((x / pow2 m) % pow2 (width - m) = 0 && x % pow2 m <= y)) /\
           ((y <= x) == ((x / pow2 m) % pow2 (width - m) <> 0 || y <= x % pow2 m)))

val lemma_rewrite (number:expr -> GTot int) (truth:expr -> GTot bool) (e result:expr)
  : Lemma (requires model number truth /\ D.scoped [] e /\ rewrite e == Some result)
          (ensures D.scoped [] result /\ get_sort e == bool_sort /\
                   get_sort result == bool_sort /\ truth e == truth result)

val lemma_check (number:expr -> GTot int) (truth:expr -> GTot bool) (a b:expr)
  : Lemma (requires model number truth /\ check a b)
          (ensures D.scoped [] a /\ D.scoped [] b /\ get_sort a == bool_sort /\
                   get_sort b == bool_sort /\ truth a == truth b)
