module Z3.Bv.PowerContext

#set-options "--fuel 3 --ifuel 1 --z3rlimit 10 --smtencoding.nl_arith_repr native"

open Z3.Ast.Syntax
module BV = Z3.Bv.Soundness
module D = Z3.Ast.Scope
module K = Z3.Bv.Bitwise
module P = Z3.Bv.PowerOfTwo
module S = Z3.Bv.Slice

let rewrite (e:expr) : option expr =
  match e with
  | App f [a; b] ->
    if not (Some? (K.classify f [a; b])) then None
    else (match P.rewrite a with
          | Some c -> Some (App f [c; b])
          | None -> (match P.rewrite b with Some c -> Some (App f [a; c]) | None -> None))
  | _ -> None

let matches (a b:expr) : bool =
  match rewrite a with Some c -> S.check c b | None -> false

let check (a b:expr) : bool =
  Some? (expression_budget 512 a) && Some? (expression_budget 512 b) &&
  D.scoped [] a && D.scoped [] b && (matches a b || matches b a)

val lemma_width (a b:expr)
  : Lemma (requires check a b)
          (ensures (match get_sort a with
                   | SortApp (BvSymbol w) [] -> w > 0 /\ w <= 4096 /\ get_sort b == get_sort a
                   | _ -> False))

val lemma_check (number:expr -> GTot int) (truth:expr -> GTot bool) (a b:expr)
  : Lemma (requires P.model number truth /\ S.model number /\
                    BV.choice_model number truth /\ S.guard_model number truth /\ check a b)
          (ensures get_sort a == get_sort b /\ number a == number b)
