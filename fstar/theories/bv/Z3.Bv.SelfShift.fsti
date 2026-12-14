module Z3.Bv.SelfShift

#set-options "--fuel 3 --ifuel 1 --z3rlimit 10 --smtencoding.nl_arith_repr native"

open Z3.Ast.Syntax
module B = Z3.Bv.Syntax
module BV = Z3.Bv.Soundness
module D = Z3.Ast.Scope
module S = Z3.Bv.Slice

let parts (e:expr) : option (pos & expr) =
  match S.classify e with
  | Some (w, S.VariableShift S.LogicalRight v amount x) ->
    if w <= 4096 && v = w && amount = x then Some (w, x) else None
  | _ -> None

let rewrite (e:expr) : option expr =
  match parts e with Some (w, _) -> Some (B.literal w 0) | None -> None

let check (a b:expr) : bool =
  Some? (expression_budget 512 a) && Some? (expression_budget 512 b) &&
  D.scoped [] a && D.scoped [] b && (rewrite a = Some b || rewrite b = Some a)

val lemma_width (a b:expr)
  : Lemma (requires check a b)
          (ensures (match get_sort a with
                   | SortApp (BvSymbol w) [] -> w > 0 /\ w <= 4096 /\ get_sort b == get_sort a
                   | _ -> False))

val lemma_check (number:expr -> GTot int) (truth:expr -> GTot bool) (a b:expr)
  : Lemma (requires BV.word_model number truth /\ S.model number /\ check a b)
          (ensures get_sort a == get_sort b /\ number a == number b)
