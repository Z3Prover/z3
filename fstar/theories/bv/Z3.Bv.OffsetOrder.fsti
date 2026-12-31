module Z3.Bv.OffsetOrder

#set-options "--fuel 3 --ifuel 1 --z3rlimit 10"

open Z3.Ast.Syntax
open Z3.Bv.Syntax
module B = Z3.Bv.Syntax
module BV = Z3.Bv.Soundness
module D = Z3.Ast.Scope
module P = Z3.Bv.Linear
module R = Z3.Proof.Clause

type offset = { bits:pos; amount:nat; tail:list expr }

let offset_sum (e:expr) : option offset =
  match e with
  | App f (head :: tail) ->
    (match P.classify f (head :: tail), B.numeral head with
     | Some (w, P.Add), Some (q, n) ->
       if w = q && Cons? tail && 0 <= n && n < pow2 w
       then Some {bits = w; amount = n; tail = tail}
       else None
     | _, _ -> None)
  | _ -> None

let is_tail (w:pos) (tail:list expr) (e:expr) : bool =
  match tail with
  | [x] -> e = x
  | _ ->
    Cons? tail &&
    (match e with
     | App f args -> args = tail && P.classify f args = Some (w, P.Add)
     | _ -> false)

let bound (a b:expr) : bool =
  match B.unsigned_parts a, B.unsigned_parts b with
  | Some c, Some d ->
    (match B.numeral c.lhs, offset_sum c.rhs with
     | Some (w, n), Some p ->
       c.relation = B.op_ule && d.relation = B.op_ule &&
       c.width = w && d.width = w && p.bits = w && n = p.amount &&
       B.numeral d.rhs = Some (w, pow2 w - 1 - n) &&
       (match p.tail with [x] -> d.lhs = x | _ -> false)
     | _, _ -> false)
  | _, _ -> false

let difference (a b:expr) : bool =
  match B.unsigned_parts a, B.unsigned_parts b with
  | Some c, Some d ->
    (match offset_sum c.lhs, offset_sum c.rhs with
     | Some p, Some q ->
       c.relation = B.op_ule && d.relation = B.op_ule &&
       c.width = p.bits && c.width = q.bits && d.width = c.width &&
       p.tail = q.tail && p.amount <= q.amount && d.rhs = c.rhs &&
       B.numeral d.lhs = Some (c.width, q.amount - p.amount)
     | _, _ -> false)
  | _, _ -> false

let interval (a b:expr) : bool =
  match B.unsigned_parts a, b with
  | Some c, App f [lower; upper] ->
    f = R.and_decl [lower; upper] && c.relation = B.op_ule &&
    (match offset_sum c.lhs, offset_sum c.rhs,
           B.unsigned_parts lower, B.unsigned_parts upper with
     | Some p, Some q, Some lo, Some hi ->
       c.width = p.bits && c.width = q.bits &&
       lo.width = c.width && hi.width = c.width &&
       lo.relation = B.op_ule && hi.relation = B.op_ule &&
       p.tail = q.tail && p.amount > q.amount &&
       lo.rhs = hi.lhs && is_tail c.width p.tail lo.rhs &&
       B.numeral lo.lhs = Some (c.width, pow2 c.width - p.amount) &&
       B.numeral hi.rhs = Some (c.width, pow2 c.width - q.amount - 1)
     | _, _, _, _ -> false)
  | _, _ -> false

let forward (a b:expr) : bool = bound a b || difference a b || interval a b

let check (a b:expr) : bool =
  Some? (expression_budget 512 a) && Some? (expression_budget 512 b) &&
  D.scoped [] a && D.scoped [] b && (forward a b || forward b a)

let model (number:expr -> GTot int) (truth:expr -> GTot bool) =
  BV.order_model number truth /\ BV.boolean_model truth /\ P.model number

val lemma_check (number:expr -> GTot int) (truth:expr -> GTot bool) (a b:expr)
  : Lemma (requires model number truth /\ check a b)
          (ensures get_sort a == bool_sort /\ get_sort b == bool_sort /\ truth a == truth b)
