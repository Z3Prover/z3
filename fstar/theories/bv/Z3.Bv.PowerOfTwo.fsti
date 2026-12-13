module Z3.Bv.PowerOfTwo

#set-options "--fuel 3 --ifuel 1 --z3rlimit 10 --smtencoding.nl_arith_repr native"

open Z3.Ast.Syntax
module B = Z3.Bv.Syntax
module BV = Z3.Bv.Soundness
module D = Z3.Ast.Scope
module Linear = Z3.Bv.Linear
module Slice = Z3.Bv.Slice

let model (number:expr -> GTot int) (truth:expr -> GTot bool) : prop =
  BV.word_model number truth /\ BV.division_model number /\ Linear.model number

type operation = | Multiply | Divide | Remainder

type reduction = {
  width:pos;
  shift:k:pos{k < width};
  kind:operation;
  operand:expr
}

let exponent (width:pos) (e:expr) : option (k:pos{k < width}) =
  match B.numeral e with
  | Some (w, n) ->
    if w <> width || n <= 1 then None
    else let k = B.needed_width w n - 1 in
      if k > 0 && k < width && n = pow2 k then Some k else None
  | None -> None

let classify (e:expr) : option reduction =
  match e with
  | App f [a; b] ->
    (match B.operation f [a; b] with
     | Some (w, op) ->
       if op = B.op_udiv || op = B.op_urem then
         (match exponent w b with
          | Some k -> Some {width = w; shift = k;
                           kind = if op = B.op_udiv then Divide else Remainder; operand = a}
          | None -> None)
       else if op = B.op_mul then
         (match exponent w a with
          | Some k -> Some {width = w; shift = k; kind = Multiply; operand = b}
          | None ->
            (match exponent w b with
             | Some k -> Some {width = w; shift = k; kind = Multiply; operand = a}
             | None -> None))
       else None
     | None -> None)
  | _ -> None

let formula (p:reduction) : expr =
  match p.kind with
  | Multiply ->
    B.concat (p.width - p.shift) p.shift
      (B.order_slice p.width (p.width - p.shift - 1) 0 p.operand)
      (B.literal p.shift 0)
  | Divide ->
    B.concat p.shift (p.width - p.shift) (B.literal p.shift 0)
      (B.order_slice p.width (p.width - 1) p.shift p.operand)
  | Remainder ->
    B.concat (p.width - p.shift) p.shift (B.literal (p.width - p.shift) 0)
      (B.order_slice p.width (p.shift - 1) 0 p.operand)

let value (p:reduction) (n:int) : int =
  match p.kind with
  | Multiply -> (n * pow2 p.shift) % pow2 p.width
  | Divide -> n / pow2 p.shift
  | Remainder -> n % pow2 p.shift

let rewrite (e:expr) : option expr =
  match classify e with Some p -> Some (formula p) | None -> None

let matches (a b:expr) : bool =
  match rewrite a with
  | Some result -> result = b || Slice.check result b
  | None -> false

let check (a b:expr) : bool =
  Some? (expression_budget 512 a) && Some? (expression_budget 512 b) &&
  D.scoped [] a && D.scoped [] b &&
  (matches a b || matches b a)

val lemma_width (a b:expr)
  : Lemma (requires check a b)
          (ensures (match get_sort a with
                   | SortApp (BvSymbol w) [] -> w > 0 /\ w <= 4096 /\ get_sort b == B.bv_sort w
                   | _ -> False))

val lemma_rewrite (number:expr -> GTot int) (truth:expr -> GTot bool) (e result:expr)
  : Lemma (requires model number truth /\ D.scoped [] e /\ rewrite e == Some result)
          (ensures D.scoped [] result /\ get_sort e == get_sort result /\
                   number e == number result)

val lemma_check (number:expr -> GTot int) (truth:expr -> GTot bool) (a b:expr)
  : Lemma (requires model number truth /\ Slice.model number /\
                    BV.choice_model number truth /\ Slice.guard_model number truth /\ check a b)
          (ensures D.scoped [] a /\ D.scoped [] b /\ get_sort a == get_sort b /\
                   number a == number b)
