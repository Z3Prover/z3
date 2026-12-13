module Z3.Bv.BlockArithmetic

#set-options "--fuel 3 --ifuel 1 --z3rlimit 10 --smtencoding.nl_arith_repr native"

open Z3.Ast.Syntax
open Z3.Bv.Syntax
module B = Z3.Bv.Syntax
module BV = Z3.Bv.Soundness
module D = Z3.Ast.Scope
module Slice = Z3.Bv.Slice

let blocks (a b:expr) : option B.concatenation =
  match B.concat_parts a, B.concat_parts b with
  | Some x, Some y ->
    if x.left_width = y.left_width && x.right_width = y.right_width &&
       B.numeral x.right = Some (x.right_width, 0) &&
       B.numeral y.left = Some (y.left_width, 0)
    then Some {x with right = y.right} else None
  | _, _ -> None

let classify (e:expr) : option B.concatenation =
  match e with
  | App f [a; b] ->
    (match B.operation f [a; b] with
     | Some (_, op) ->
       if op = B.op_add then
         (match blocks a b with Some p -> Some p | None -> blocks b a)
       else None
     | None -> None)
  | _ -> None

let formula (p:B.concatenation) : expr =
  B.concat p.left_width p.right_width p.left p.right

let rewrite (e:expr) : option expr =
  match classify e with Some p -> Some (formula p) | None -> None

let matches (a b:expr) : bool =
  match rewrite a with
  | Some result -> result = b || Slice.check result b
  | None -> false

let check (a b:expr) : bool =
  Some? (expression_budget 512 a) && Some? (expression_budget 512 b) &&
  D.scoped [] a && D.scoped [] b && (matches a b || matches b a)

val lemma_width (a b:expr)
  : Lemma (requires check a b)
          (ensures (match get_sort a with
                   | SortApp (BvSymbol w) [] -> w > 0 /\ w <= 4096 /\ get_sort b == B.bv_sort w
                   | _ -> False))

val lemma_rewrite (number:expr -> GTot int) (truth:expr -> GTot bool) (e result:expr)
  : Lemma (requires BV.word_model number truth /\ D.scoped [] e /\ rewrite e == Some result)
          (ensures D.scoped [] result /\ get_sort e == get_sort result /\ number e == number result)

val lemma_check (number:expr -> GTot int) (truth:expr -> GTot bool) (a b:expr)
  : Lemma (requires BV.word_model number truth /\ Slice.model number /\
                    BV.choice_model number truth /\ Slice.guard_model number truth /\ check a b)
          (ensures D.scoped [] a /\ D.scoped [] b /\ get_sort a == get_sort b /\ number a == number b)
